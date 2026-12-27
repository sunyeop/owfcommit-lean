import OwfCommit.Arguments.Provers.SelectedWire

/-! The selected graph execution immediately before its external
receiver call. The prior contains no tape of that receiver. -/
namespace OwfCommit.NPPreEdge

open ClassicalInteraction ArgumentReduction RelationExecution ProverInstruments
open GraphInteraction HamiltonianProtocol ProverResponseLaw NativeSenderOpening
open scoped Classical
noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 1400

open private OwfCommit.NPSelectedWire.liveRelay OwfCommit.NPSelectedWire.sender
  OwfCommit.NPSelectedWire.reportLive OwfCommit.NPSelectedWire.select_map from OwfCommit.Arguments.Provers.SelectedWire
open private OwfCommit.ProverResponseLaw.select_bind OwfCommit.ProverResponseLaw.support_pure_finite
  OwfCommit.ProverResponseLaw.support_map_finite OwfCommit.ProverResponseLaw.support_bind_finite
  OwfCommit.ProverResponseLaw.commitEdges_finite OwfCommit.ProverResponseLaw.process_finite
  OwfCommit.ProverResponseLaw.select_finite OwfCommit.ProverResponseLaw.action_finite from OwfCommit.Arguments.Graph.ProverResponseLaw

variable {K : ReductionModel} {R : Relation} (U : Family R) (D : WitnessPreservingReduction K R)
  (A : U.Program) (P : BitProtocol) (n : ℕ)

/-- A live path at the selected edge, after the earlier commitments
and before meeting the external receiver. -/
structure Checkpoint where
  statement : Message
  falseInstance : ¬ HasWitness R statement
  graph : GraphInstance
  graph_eq : graph = D.target n statement
  repetition : ℕ
  edge : Edge graph.vertices
  earlier : Commitments graph.vertices
  dim : ℕ
  control : U.Control A n
  state : State dim
  remaining : List (Edge graph.vertices)

local notation "Frame" => Checkpoint U D A n
local notation "Mem" => U.machines.Memory A n
local notation "Prepared₀" => Prepared (U.machines.Memory A n) P n

/-- Retain each live prepared value with its exact conditional state.
Fallback and abort share the rejected output of this experiment. -/
def forgetLive {σ : Type} {P : BitProtocol} {n : ℕ} : Option (Prepared σ P n) → Option (Prepared σ P n)
  | some (.live x G j t s) => some (.live x G j t s)
  | _ => none

/-- Simulate the actual earlier graph commitments. A missing selected
slot or an earlier abort produces no receiver call. -/
def localPrior (sample : FalseSample R) (slot j : ℕ) : Mem → PMF (Option Frame)
  | ⟨dim,s⟩ =>
    let G := D.target n sample.statement
    match (edgeOrder G.vertices)[slot]? with
    | none => PMF.pure none
    | some edge =>
      (((U.circuits A P n sample.statement G dim).toProver).commitEdges P n j
        ((edgeOrder G.vertices).take slot) (fun _ => []) s).map
          (Option.map fun (earlier,s') =>
            { statement := sample.statement
              falseInstance := sample.falseInstance
              graph := G
              graph_eq := rfl
              repetition := j
              edge := edge
              earlier := earlier
              dim := dim
              control := s'.1
              state := s'.2
              remaining := (edgeOrder G.vertices).drop (slot+1) })

/-- The generator and repetition choice are the original ones. The
fallback branch is sent to the rejected outcome before the receiver call. -/
def prior (slot : ℕ) : PMF (Option Frame) :=
  (U.generate A n).bind fun sample =>
    SelectedWire.select (U.machines.sampleRun D WireSoundness.verifier A P n sample)
      (PMF.pure none) (localPrior U D A P n sample slot) (SequentialSoundness.logSquaredRounds n)

def edgeCircuit (q : Frame) : Circuit :=
  NPChallengerWire.atEdge
    (OwfCommit.NPSelectedWire.sender U A P n q.statement q.graph q.repetition q.edge (q.control,q.state))
    (U.circuits A P n q.statement q.graph q.dim) q.repetition q.edge q.earlier (q.control,q.state)

variable (valid : PublicStop.Rule)

/-- Call the actual public-stop receiver once at the selected edge.
Use its transcript and posterior for the independent suffix commitment
simulations, then repack the live prepared state. -/
def resume : Option Frame → PMF (Option Prepared₀)
  | none => PMF.pure none
  | some q =>
    ((NativeSenderOpening.run (edgeCircuit U D A P n q) P n (valid.valid n)).bind fun
      | none => PMF.pure none
      | some p =>
        ((U.circuits A P n q.statement q.graph q.dim).toProver).commitEdges P n q.repetition
          q.remaining (Function.update q.earlier q.edge p.transcript) (p.control,p.state)).map
        (OwfCommit.NPSelectedWire.reportLive U A P n q.statement q.graph q.repetition)

private theorem fallback_forgotten (G : GraphInstance) (slot : ℕ) :
    (NPSelectedWire.fallbackRelay U A P n valid G slot).map forgetLive = PMF.pure none := by
  rw [NPSelectedWire.fallbackRelay_eq,NPSelectedWire.fallbackSlot,PMF.map_comp,fallbackBefore,PMF.map_bind]
  trans (PMF.uniformOfFintype (Edge G.vertices → Bits (P.senderCoins n))).bind fun _ => PMF.pure none
  · apply congrArg (PMF.bind _)
    funext s
    rw [PMF.map_comp]
    calc
      _ = (PMF.uniformOfFintype (Edge G.vertices → Bits (P.receiverCoins n))).map (fun _ => none) := by
        apply congrArg (PMF.map · _)
        funext r
        change forgetLive (NPSelectedWire.screen U A P n valid slot (.fallback G (Equiv.refl _) s r)) = none
        cases hit : (edgeOrder G.vertices)[slot]? with
        | none => simp [NPSelectedWire.screen,Prepared.graph,hit,forgetLive]
        | some e =>
          simp only [NPSelectedWire.screen,Prepared.graph,hit]
          change forgetLive (if valid.valid n ((.fallback G (Equiv.refl _) s r : Prepared₀).transcripts e)
            then some (.fallback G (Equiv.refl _) s r) else none) = none
          split <;> rfl
      _ = _ := PMF.map_const _ _
  · exact PMF.bind_const _ _

private theorem local_eq (sample : FalseSample R) (slot j : ℕ) (memory : Mem) :
    (NPSelectedWire.liveSlot U A P n valid sample.statement (D.target n sample.statement) slot j memory).map
      forgetLive = (localPrior U D A P n sample slot j memory).bind (resume U D A P n valid) := by
  obtain ⟨dim,s⟩ := memory
  rw [NPSelectedWire.liveSlot,localPrior]
  cases hit : (edgeOrder (D.target n sample.statement).vertices)[slot]? with
  | none => rw [PMF.pure_map,PMF.pure_bind]; rfl
  | some e =>
    dsimp only
    rw [OwfCommit.NPSelectedWire.liveRelay,PMF.map_comp,NPChallengerWire.relay,PMF.map_bind,PMF.bind_map]
    apply congrArg (PMF.bind _)
    funext row
    rcases row with _ | ⟨earlier,priorState⟩
    · rw [PMF.pure_map]; rfl
    · obtain ⟨control,state⟩ := priorState
      change _ = resume U D A P n valid (some
        ⟨sample.statement,sample.falseInstance,D.target n sample.statement,rfl,j,e,earlier,dim,
          control,state,(edgeOrder (D.target n sample.statement).vertices).drop (slot+1)⟩)
      unfold resume
      congr 1
      · funext out
        cases out <;> rfl
      · dsimp only [edgeCircuit]
        apply congrArg (PMF.bind _)
        funext result
        cases result <;> rfl

/-- The stopped selected-edge law after discarding fallback is exactly
the prior followed by the real edge call and the remaining commitments. -/
theorem selected_eq (slot : ℕ) :
    (NPSelectedWire.selected U D A P n valid slot).map forgetLive =
      (prior U D A P n slot).bind (resume U D A P n valid) := by
  rw [NPSelectedWire.selected,prior,PMF.map_bind,PMF.bind_bind]
  apply congrArg (PMF.bind _)
  funext sample
  dsimp only
  rw [OwfCommit.NPSelectedWire.select_map,OwfCommit.ProverResponseLaw.select_bind,
    fallback_forgotten U A P n valid,PMF.pure_bind]
  have noCall : resume U D A P n valid none = PMF.pure none := rfl
  rw [noCall]
  apply congrArg (fun live => SelectedWire.select (U.machines.sampleRun D WireSoundness.verifier A P n sample)
    (PMF.pure none) live (SequentialSoundness.logSquaredRounds n))
  funext j memory
  exact local_eq U D A P n valid sample slot j memory

private theorem localPrior_finite (sample : FalseSample R) (slot j : ℕ) (memory : Mem) :
    (localPrior U D A P n sample slot j memory).support.Finite := by
  obtain ⟨dim,s⟩ := memory
  rw [localPrior]
  dsimp only
  cases hit : (edgeOrder (D.target n sample.statement).vertices)[slot]? with
  | none => exact OwfCommit.ProverResponseLaw.support_pure_finite _
  | some edge =>
    apply OwfCommit.ProverResponseLaw.support_map_finite
    apply OwfCommit.ProverResponseLaw.commitEdges_finite
    intro j edge earlier t σ
    exact OwfCommit.ProverResponseLaw.action_finite
      ((U.circuits A P n sample.statement (D.target n sample.statement) dim).send j edge earlier t σ.1) σ.2

private theorem sampleRun_finite (sample : FalseSample R) (j : ℕ) :
    ((U.machines.sampleRun D WireSoundness.verifier A P n sample).run j).support.Finite := by
  let G := D.target n sample.statement
  let B := U.machines.prover A P n sample.statement G
  have commit (j st) : (B.commit P n j st).support.Finite := by
    apply OwfCommit.ProverResponseLaw.commitEdges_finite
    intro j e earlier t s
    rcases s with ⟨d,c,ρ⟩
    exact OwfCommit.ProverResponseLaw.support_map_finite _ _
      (OwfCommit.ProverResponseLaw.action_finite ((U.circuits A P n sample.statement G d).send j e earlier t c) ρ)
  have answer (j t b s) : (B.answer j t b s).support.Finite := by
    rcases s with ⟨d,c,ρ⟩
    exact OwfCommit.ProverResponseLaw.support_map_finite _ _
      (OwfCommit.ProverResponseLaw.action_finite ((U.circuits A P n sample.statement G d).answer j t b c) ρ)
  apply OwfCommit.ProverResponseLaw.process_finite
  · exact OwfCommit.ProverResponseLaw.support_pure_finite _
  · intro j st
    change (B.round P n (WireSoundness.verifier P n G) j st).support.Finite
    unfold Prover.round
    apply OwfCommit.ProverResponseLaw.support_bind_finite _ _ (commit j st)
    intro history
    apply OwfCommit.ProverResponseLaw.support_bind_finite _ _ (Set.toFinite _)
    intro b
    cases history with
    | none => exact OwfCommit.ProverResponseLaw.support_pure_finite _
    | some q => exact OwfCommit.ProverResponseLaw.support_map_finite _ _ (answer j q.1 b q.2)

/-- Finite generation gives a finite prior before the receiver samples
its own tape. The proof keeps every earlier instrument posterior. -/
theorem prior_finite (slot : ℕ) (generated : (U.generate A n).support.Finite) :
    (prior U D A P n slot).support.Finite := by
  unfold prior
  apply OwfCommit.ProverResponseLaw.support_bind_finite _ _ generated
  intro sample
  exact OwfCommit.ProverResponseLaw.select_finite _ _ _
    (sampleRun_finite U D A P n sample)
    (OwfCommit.ProverResponseLaw.support_pure_finite _)
    (localPrior_finite U D A P n sample slot) _

private theorem support_select_live {σ X : Type} (process : PrefixExecution.Process σ)
    (live : ℕ → σ → PMF (Option X)) (k : ℕ) (q : X)
    (present : some q ∈ (SelectedWire.select process (PMF.pure none) live k).support) :
    ∃ j s, some q ∈ (live j s).support := by
  induction k with
  | zero =>
    simp only [SelectedWire.select,PMF.mem_support_pure_iff,reduceCtorEq] at present
  | succ k ih =>
    rw [SelectedWire.select,PMF.mem_support_bind_iff] at present
    obtain ⟨coin,_,present⟩ := present
    cases coin with
    | false => exact ih present
    | true =>
      simp only [ite_true,PMF.mem_support_bind_iff] at present
      obtain ⟨result,_,present⟩ := present
      cases result with
      | none => simp only [PMF.mem_support_pure_iff,reduceCtorEq] at present
      | some s => exact ⟨k,s,present⟩

private theorem localPrior_support (sample : FalseSample R) (slot j : ℕ) (memory : Mem) (q : Frame)
    (present : some q ∈ (localPrior U D A P n sample slot j memory).support) :
    (edgeOrder q.graph.vertices)[slot]? = some q.edge ∧
      q.remaining = (edgeOrder q.graph.vertices).drop (slot+1) := by
  obtain ⟨dim,s⟩ := memory
  rw [localPrior] at present
  dsimp only at present
  cases hit : (edgeOrder (D.target n sample.statement).vertices)[slot]? with
  | none =>
    rw [hit] at present
    simp only [PMF.mem_support_pure_iff,reduceCtorEq] at present
  | some e =>
    rw [hit,PMF.mem_support_map_iff] at present
    obtain ⟨row,_,report⟩ := present
    rcases row with _ | ⟨earlier,state⟩
    · simp only [Option.map_none,reduceCtorEq] at report
    · simp only [Option.map_some] at report
      cases report
      exact ⟨hit,rfl⟩

/-- A live prior outcome carries the edge at the selected slot. Its
remaining list is precisely the strict suffix of the original schedule. -/
theorem prior_support_schedule (slot : ℕ) (q : Frame)
    (present : some q ∈ (prior U D A P n slot).support) :
    (edgeOrder q.graph.vertices)[slot]? = some q.edge ∧
      q.remaining = (edgeOrder q.graph.vertices).drop (slot+1) := by
  rw [prior,PMF.mem_support_bind_iff] at present
  obtain ⟨sample,_,present⟩ := present
  obtain ⟨j,memory,live⟩ := support_select_live
    (U.machines.sampleRun D WireSoundness.verifier A P n sample)
    (localPrior U D A P n sample slot) _ q present
  exact localPrior_support U D A P n sample slot j memory q live

/-- The resumed selected edge cannot appear in the list executed by the
suffix commitment simulation. -/
theorem prior_support (slot : ℕ) (q : Frame)
    (present : some q ∈ (prior U D A P n slot).support) :
    (edgeOrder q.graph.vertices)[slot]? = some q.edge ∧ q.edge ∉ q.remaining := by
  obtain ⟨hit,suffix⟩ := prior_support_schedule U D A P n slot q present
  refine ⟨hit,?_⟩
  obtain ⟨within,edgeEq⟩ := List.getElem?_eq_some_iff.mp hit
  have schedule : edgeOrder q.graph.vertices =
      (edgeOrder q.graph.vertices).take slot ++ q.edge :: (edgeOrder q.graph.vertices).drop (slot+1) := by
    conv_lhs => rw [← List.take_append_drop slot (edgeOrder q.graph.vertices)]
    rw [List.drop_eq_getElem_cons within,edgeEq]
  have distinct := ProtocolCost.edgeOrder_nodup q.graph.vertices
  rw [schedule] at distinct
  rw [suffix]
  exact (List.nodup_cons.mp (List.nodup_append.mp distinct).2.1).1

/-- Starting from any checkpoint, the external receiver and the later
commitment instruments have finite joint output support. -/
theorem resume_finite (q : Option Frame) : (resume U D A P n valid q).support.Finite := by
  cases q with
  | none => exact OwfCommit.ProverResponseLaw.support_pure_finite _
  | some q =>
    let C := edgeCircuit U D A P n q
    have initial : (NativeSenderOpening.process C P n (valid.valid n)).initial.support.Finite :=
      OwfCommit.ProverResponseLaw.support_map_finite _ _ (Set.toFinite _)
    have step (j : ℕ) (p : Position C P n) :
        ((NativeSenderOpening.process C P n (valid.valid n)).step j p).support.Finite :=
      OwfCommit.ProverResponseLaw.support_map_finite _ _
        (OwfCommit.ProverResponseLaw.action_finite (C.send j p.transcript p.control) p.state)
    rw [resume]
    apply OwfCommit.ProverResponseLaw.support_map_finite
    apply OwfCommit.ProverResponseLaw.support_bind_finite _ _
      (OwfCommit.ProverResponseLaw.process_finite _ initial step (P.rounds n))
    intro out
    cases out with
    | none => exact OwfCommit.ProverResponseLaw.support_pure_finite _
    | some p =>
      apply OwfCommit.ProverResponseLaw.commitEdges_finite
      intro j edge earlier t s
      exact OwfCommit.ProverResponseLaw.action_finite
        ((U.circuits A P n q.statement q.graph q.dim).send j edge earlier t s.1) s.2

end
end OwfCommit.NPPreEdge
