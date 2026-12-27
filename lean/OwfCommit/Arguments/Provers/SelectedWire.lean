import OwfCommit.Arguments.Provers.ChallengerWire
import OwfCommit.Binding.NativeTape

/-! The externally supplied receiver tape at one preselected public
slot has the same joint law as the ordinary selected prover experiment. -/
namespace OwfCommit.NPSelectedWire

open ClassicalInteraction ArgumentReduction RelationExecution ProverInstruments
open GraphInteraction HamiltonianProtocol ProverResponseLaw NativeSenderOpening
open scoped Classical
noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {K : ReductionModel} {R : Relation} (U : Family R) (D : WitnessPreservingReduction K R)
  (A : U.Program) (P : BitProtocol) (n : ℕ) (valid : PublicStop.Rule)

local notation "Mem" => U.machines.Memory A n
local notation "Prepared₀" => Prepared Mem P n
local notation "layouts" => U.machines.prover A P n

/-- A missing edge, a previous abort, or an invalid selected transcript
has no accepted prepared state. The original state survives every live case. -/
def screen (slot : ℕ) : Prepared₀ → Option Prepared₀
  | .abort _ => none
  | p => do
    let e ← (edgeOrder p.graph.vertices)[slot]?
    if valid.valid n (p.transcripts e) then some p else none

section FixedMemory

variable (x : Message) (G : GraphInstance) {d : ℕ}

local notation "LocalMem" => U.Control A n × State d
local notation "native" => (U.circuits A P n x G d).toProver

private def packMemory (σ : LocalMem) : Mem := ⟨d,σ⟩

private def packReport {X : Type} : Option (X × LocalMem) → Option (X × Mem) :=
  Option.map fun (out,σ) => (out,packMemory U A n σ)

private theorem send_packed (j : ℕ) (e : Edge G.vertices) (earlier : Commitments G.vertices)
    (t : Transcript) (s : LocalMem) :
    (layouts x G).send j e earlier t (packMemory U A n s) =
      ((native).send j e earlier t s).map (packReport U A n) := rfl

private theorem bitRounds_packed (j : ℕ) (e : Edge G.vertices) (earlier : Commitments G.vertices)
    (r : Bits (P.receiverCoins n)) (count : ℕ) (t : Transcript) (s : LocalMem) :
    (layouts x G).bitRounds P n j e earlier r count t (packMemory U A n s) =
      ((native).bitRounds P n j e earlier r count t s).map (packReport U A n) := by
  induction count generalizing t s with
  | zero => rw [Prover.bitRounds,Prover.bitRounds,PMF.pure_map]; rfl
  | succ count ih =>
    rw [Prover.bitRounds,Prover.bitRounds,send_packed,PMF.bind_map,PMF.map_bind]
    apply congrArg (PMF.bind _)
    funext out
    rcases out with _ | ⟨word,next⟩
    · simp only [Function.comp_apply,packReport,Option.map_none,PMF.pure_map]
    · exact ih _ next

private theorem commitEdges_packed (j : ℕ) (es : List (Edge G.vertices)) (t : Commitments G.vertices) (s : LocalMem) :
    (layouts x G).commitEdges P n j es t (packMemory U A n s) =
      ((native).commitEdges P n j es t s).map (packReport U A n) := by
  induction es generalizing t s with
  | nil => rw [Prover.commitEdges,Prover.commitEdges,PMF.pure_map]; rfl
  | cons e es ih =>
    rw [Prover.commitEdges,Prover.commitEdges,PMF.map_bind]
    apply congrArg (PMF.bind _)
    funext r
    rw [bitRounds_packed U A P n x G j e t r,PMF.bind_map,PMF.map_bind]
    apply congrArg (PMF.bind _)
    funext out
    rcases out with _ | ⟨word,next⟩
    · simp only [Function.comp_apply,packReport,Option.map_none,PMF.pure_map]
    · exact ih _ next

/-- Packaging the private state dimension keeps every outcome of the
actual commitment instruments and every conditional posterior. -/
theorem commit_packed (j : ℕ) (s : LocalMem) :
    (layouts x G).commit P n j (packMemory U A n s) = ((native).commit P n j s).map (packReport U A n) :=
  commitEdges_packed U A P n x G j _ _ s

private def sender (j : ℕ) (e : Edge G.vertices) (s : LocalMem) : Circuit where
  memory := d
  output := d
  Control := U.Control A n
  control := s.1
  initial := s.2
  send _ := (U.circuits A P n x G d).send j e (fun _ => [])
  prepare := fun _ _ => ⟨1,fun _ => 1,by simp⟩
  bit := fun _ _ _ => false
  witness := fun _ _ _ => []
  distinguish := fun _ _ => InstrumentComposition.sample (PMF.pure false) d

private def reportLive (j : ℕ) : Option (Commitments G.vertices × LocalMem) → Option Prepared₀ :=
  Option.map fun (t,s) => .live x G j t (packMemory U A n s)

private def liveRelay (j : ℕ) (e : Edge G.vertices) (first last : List (Edge G.vertices)) (s : LocalMem) :
    PMF (Option Prepared₀) :=
  (NPChallengerWire.relay valid P n (sender U A P n x G j e s) (U.circuits A P n x G d) j e
    first last (fun _ => []) s).map (reportLive U A P n x G j)

private def screenAt (j : ℕ) (e : Edge G.vertices) : Option (Commitments G.vertices × Mem) → Option Prepared₀
  | none => none
  | some (t,s) => if valid.valid n (t e) then some (.live x G j t s) else none

private theorem liveRelay_eq (j : ℕ) (e : Edge G.vertices) (first last : List (Edge G.vertices))
    (schedule : edgeOrder G.vertices = first ++ e :: last) (s : LocalMem) :
    liveRelay U A P n valid x G j e first last s =
      ((layouts x G).commit P n j (packMemory U A n s)).map (screenAt U A P n valid x G j e) := by
  rw [liveRelay,NPChallengerWire.scheduled _ _ _ _ _ _ _ _ _ schedule,commit_packed,
    PMF.map_comp,PMF.map_comp]
  apply congrArg (PMF.map · _)
  funext out
  rcases out with _ | ⟨t,s'⟩
  · rfl
  · by_cases ok : valid.valid n (t e) = true <;>
      simp [Function.comp_apply,NPChallengerWire.screenEdge,reportLive,screenAt,packReport,ok]

end FixedMemory

section Selected

variable (x : Message) (G : GraphInstance)

/-- Use the scheduled external receiver just at the chosen live slot.
Missing slots abort before making a receiver call. -/
def liveSlot (slot j : ℕ) : Mem → PMF (Option Prepared₀)
  | ⟨_,s⟩ => match (edgeOrder G.vertices)[slot]? with
    | none => PMF.pure none
    | some e => liveRelay U A P n valid x G j e ((edgeOrder G.vertices).take slot)
        ((edgeOrder G.vertices).drop (slot+1)) s

theorem liveSlot_eq (slot j : ℕ) (s : Mem) :
    liveSlot U A P n valid x G slot j s =
      (liveBefore P n x G (layouts x G) j s).map (screen U A P n valid slot) := by
  obtain ⟨d,σ⟩ := s
  rw [liveSlot,liveBefore,PMF.map_comp]
  cases hit : (edgeOrder G.vertices)[slot]? with
  | none =>
    apply Eq.symm
    trans ((layouts x G).commit P n j ⟨d,σ⟩).map (fun _ => none)
    · apply congrArg (PMF.map · _)
      funext a
      rcases a with _ | ⟨t,s⟩
      · rfl
      · simp [Function.comp_apply,screen,Prepared.graph,Prepared.transcripts,hit]
    · exact PMF.map_const _ _
  | some e =>
    obtain ⟨room,edge⟩ := List.getElem?_eq_some_iff.mp hit
    have schedule : edgeOrder G.vertices = (edgeOrder G.vertices).take slot ++
        e :: (edgeOrder G.vertices).drop (slot+1) := by
      conv_lhs => rw [← List.take_append_drop slot (edgeOrder G.vertices)]
      rw [List.drop_eq_getElem_cons room,edge]
    refine (liveRelay_eq U A P n valid x G j e _ _ schedule σ).trans ?_
    apply congrArg (PMF.map · _)
    funext out
    rcases out with _ | ⟨t,s⟩
    · rfl
    · simp [Function.comp_apply,screen,screenAt,Prepared.graph,Prepared.transcripts,hit]

/-- The fallback selected by the original repetition sampler retains both
honest tapes, with exactly the same slot and transcript rejection. -/
def fallbackSlot (slot : ℕ) : PMF (Option Prepared₀) :=
  (fallbackBefore P n G).map (screen U A P n valid slot)

end Selected

section HonestFallback

open private OwfCommit.ProverResponseLaw.Response.scalarState OwfCommit.ProverResponseLaw.Response.deterministic
  from OwfCommit.Arguments.Graph.ProverResponseLaw
open private OwfCommit.NPChallengerWire.future OwfCommit.NPChallengerWire.run_future
  OwfCommit.NPChallengerWire.future_dead from OwfCommit.Arguments.Provers.ChallengerWire

private theorem deterministic_run (w : Message) (σ : State 1) :
    (OwfCommit.ProverResponseLaw.Response.deterministic w).run σ = PMF.pure (some (w,(),σ)) := by
  let I := OwfCommit.ProverResponseLaw.Response.deterministic w
  have branch (a : Fin I.outcomes) : I.branch σ a = σ.density := by
    simp [I,Action.branch,OwfCommit.ProverResponseLaw.Response.deterministic]
  have weight (a : Fin I.outcomes) : I.weight σ a = 1 := by
    rw [Action.weight,branch,σ.normalized]
    rfl
  have post (a : Fin I.outcomes) : I.posterior σ a = σ := by
    cases σ with
    | mk dens pos norm =>
      unfold Action.posterior
      simp [weight,branch]
  unfold Action.run
  change (I.outcomeLaw σ).map (fun a => (I.report a).map (fun (m,c) => (m,c,I.posterior σ a))) = _
  simp only [post]
  exact PMF.map_const _ _

private def honestSender (bit : Bool) (tape : Bits (P.senderCoins n)) : Circuit where
  memory := 1
  output := 1
  Control := Unit
  control := ()
  initial := OwfCommit.ProverResponseLaw.Response.scalarState
  send _ t _ := OwfCommit.ProverResponseLaw.Response.deterministic (P.send n bit tape t)
  prepare := fun _ _ => ⟨1,fun _ => 1,by simp⟩
  bit := fun _ _ _ => bit
  witness := fun t _ _ => P.openBit n bit tape t
  distinguish := fun _ _ => InstrumentComposition.sample (PMF.pure false) 1

private def honestStep (bit : Bool) (s : Bits (P.senderCoins n)) (r : Bits (P.receiverCoins n)) (t : Transcript) :
    Transcript := t ++ [(P.send n bit s t,P.reply n r t (P.send n bit s t))]

private theorem honest_invalid (bit : Bool) (s : Bits (P.senderCoins n)) (r : Bits (P.receiverCoins n))
    (k : ℕ) (t : Transcript) (bad : valid.valid n t = false) :
    valid.valid n ((honestStep P n bit s r)^[k] t) = false := by
  induction k generalizing t with
  | zero => exact bad
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (by simp [honestStep,PublicStop.Rule.valid_snoc,bad])

private theorem honest_future (bit : Bool) (s : Bits (P.senderCoins n)) (r : Bits (P.receiverCoins n))
    (k start : ℕ) (t : Transcript) (ok : valid.valid n t = true) :
    let C := honestSender P n bit s
    let F := NativeSenderOpening.process C P n (valid.valid n)
    let endWire := (honestStep P n bit s r)^[k] t
    OwfCommit.NPChallengerWire.future F start k (some ⟨r,t,(),C.initial⟩) =
      PMF.pure (if valid.valid n endWire then some ⟨r,endWire,(),C.initial⟩ else none) := by
  induction k generalizing start t with
  | zero => simp only [OwfCommit.NPChallengerWire.future,Function.iterate_zero,id_eq,ok,ite_true]
  | succ k ih =>
    let C := honestSender P n bit s
    let pos : Position C P n := ⟨r,t,(),C.initial⟩
    let F := NativeSenderOpening.process C P n (valid.valid n)
    let target := (honestStep P n bit s r)^[k+1] t
    change OwfCommit.NPChallengerWire.future F start (k+1) (some pos) =
      PMF.pure (if valid.valid n target then some ⟨r,target,C.control,C.initial⟩ else none)
    dsimp only [target]
    rw [OwfCommit.NPChallengerWire.future]
    simp only [Function.iterate_succ_apply]
    let action := OwfCommit.ProverResponseLaw.Response.deterministic (P.send n bit s t)
    change (((action.run C.initial).map (NativeSenderOpening.reply C P n (valid.valid n) pos)).bind _) = _
    rw [deterministic_run,PMF.pure_map,PMF.pure_bind]
    by_cases next : valid.valid n (honestStep P n bit s r t) = true
    · have goes : NativeSenderOpening.reply C P n (valid.valid n) pos (some (P.send n bit s t,(),C.initial)) =
          some ⟨r,honestStep P n bit s r t,(),C.initial⟩ := ite_eq_left next
      rw [goes]
      exact ih _ _ next
    · have stops : NativeSenderOpening.reply C P n (valid.valid n) pos (some (P.send n bit s t,(),C.initial)) =
          none := ite_eq_right next
      rw [stops,OwfCommit.NPChallengerWire.future_dead]
      rw [honest_invalid P n valid bit s r k _ (Bool.eq_false_iff.mpr next)]
      rfl

private theorem honest_receiver_law (bit : Bool) (s : Bits (P.senderCoins n)) :
    (NativeSenderOpening.run (honestSender P n bit s) P n (valid.valid n)).map
      (Option.map (fun pos => pos.tape)) =
    (PMF.uniformOfFintype (Bits (P.receiverCoins n))).map (fun r =>
      if valid.valid n (P.honestTranscript n bit s r) then some r else none) := by
  rw [NativeSenderOpening.run,OwfCommit.NPChallengerWire.run_future,PMF.map_bind]
  change ((PMF.uniformOfFintype (Bits (P.receiverCoins n))).map
    (NativeSenderOpening.start (honestSender P n bit s) P n)).bind _ = _
  rw [PMF.bind_map]
  conv_rhs => rw [PMF.map]
  apply congrArg (PMF.bind _)
  funext r
  dsimp only [Function.comp_apply]
  have result := honest_future P n valid bit s r (P.rounds n) 0 [] rfl
  change OwfCommit.NPChallengerWire.future (NativeSenderOpening.process (honestSender P n bit s) P n (valid.valid n))
    0 (P.rounds n) (some (NativeSenderOpening.start (honestSender P n bit s) P n r)) = _ at result
  rw [result,PMF.pure_map]
  rw [show (honestStep P n bit s r)^[P.rounds n] [] = P.honestTranscript n bit s r from rfl]
  cases valid.valid n (P.honestTranscript n bit s r) <;> rfl

section Replace

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]

private def exchangeTape (e : X) : (X → Y) × Y ≃ (X → Y) × Y where
  toFun p := (Function.update p.1 e p.2,p.1 e)
  invFun p := (Function.update p.1 e p.2,p.1 e)
  left_inv p := by
    apply Prod.ext
    · funext j
      by_cases h : j = e
      · subst j; simp
      · simp [Function.update_of_ne h]
    · change Function.update p.1 e p.2 e = p.2
      exact Function.update_self _ _ _
  right_inv p := by
    apply Prod.ext
    · funext j
      by_cases h : j = e
      · subst j; simp
      · simp [Function.update_of_ne h]
    · change Function.update p.1 e p.2 e = p.2
      exact Function.update_self _ _ _

private theorem replace_uniform (e : X) :
    (PMF.uniformOfFintype (X → Y)).bind (fun y =>
      (PMF.uniformOfFintype Y).map (Function.update y e)) = PMF.uniformOfFintype (X → Y) := by
  let S := (X → Y) × Y
  calc
    _ = ((PMF.uniformOfFintype S).map (exchangeTape e)).map Prod.fst := by
      rw [NativeTape.Reader.uniform_pair,PMF.map_bind,PMF.map_bind]
      apply congrArg (PMF.bind _)
      funext tape
      rw [PMF.map_comp,PMF.map_comp]
      rfl
    _ = _ := by
      rw [PermutationDecoder.map_uniform,NativeTape.Reader.uniform_pair,PMF.map_bind]
      have returned (a : X → Y) : ((PMF.uniformOfFintype Y).map (a, ·)).map Prod.fst = PMF.pure a := by
        rw [PMF.map_comp]
        exact PMF.map_const _ _
      simp only [returned,PMF.bind_pure]

private theorem replace_uniform_map {Z : Type} (e : X) (view : (X → Y) → Z) :
    ((PMF.uniformOfFintype (X → Y)).bind fun v =>
      (PMF.uniformOfFintype Y).map (fun r => view (Function.update v e r))) =
        (PMF.uniformOfFintype (X → Y)).map view := by
  calc
    _ = (((PMF.uniformOfFintype (X → Y)).bind fun v =>
        (PMF.uniformOfFintype Y).map (Function.update v e)).map view) := by
      rw [PMF.map_bind]
      apply congrArg (PMF.bind _)
      funext v
      exact (PMF.map_comp (Function.update v e) (PMF.uniformOfFintype Y) view).symm
    _ = _ := congrArg (PMF.map view) (replace_uniform (X := X) (Y := Y) e)

end Replace

variable (G : GraphInstance)

/-- Use precisely the challenged edge's actual receiver for honest
fallback. All other honest tapes are sampled privately beforehand. -/
def fallbackRelay (slot : ℕ) : PMF (Option Prepared₀) :=
  match (edgeOrder G.vertices)[slot]? with
  | none => PMF.pure none
  | some e => (PMF.uniformOfFintype (Edge G.vertices → Bits (P.senderCoins n))).bind fun s =>
      (PMF.uniformOfFintype (Edge G.vertices → Bits (P.receiverCoins n))).bind fun v =>
        (NativeSenderOpening.run (honestSender P n (G.graph e) (s e)) P n (valid.valid n)).map
          (Option.map fun p => .fallback G (Equiv.refl _) s (Function.update v e p.tape))

theorem fallbackRelay_eq (slot : ℕ) :
    fallbackRelay U A P n valid G slot = fallbackSlot U A P n valid G slot := by
  rw [fallbackRelay,fallbackSlot,fallbackBefore,PMF.map_bind]
  cases hit : (edgeOrder G.vertices)[slot]? with
  | none =>
    symm
    trans (PMF.uniformOfFintype (Edge G.vertices → Bits (P.senderCoins n))).bind (fun _ => PMF.pure none)
    · apply congrArg (PMF.bind _)
      funext s
      rw [PMF.map_comp]
      change (PMF.uniformOfFintype (Edge G.vertices → Bits (P.receiverCoins n))).map _ = _
      trans (PMF.uniformOfFintype (Edge G.vertices → Bits (P.receiverCoins n))).map (fun _ => none)
      · apply congrArg (PMF.map · _)
        funext r
        simp [Function.comp_apply,screen,Prepared.graph,hit]
      · exact PMF.map_const _ _
    · exact PMF.bind_const _ _
  | some e =>
    apply congrArg (PMF.bind _)
    funext s
    rw [PMF.map_comp]
    let view : (Edge G.vertices → Bits (P.receiverCoins n)) → Option Prepared₀ :=
      fun r => screen U A P n valid slot (.fallback G (Equiv.refl _) s r)
    change _ = (PMF.uniformOfFintype (Edge G.vertices → Bits (P.receiverCoins n))).map view
    refine Eq.trans ?_ (replace_uniform_map (X := Edge G.vertices) (Y := Bits (P.receiverCoins n)) e view)
    apply congrArg (PMF.bind _)
    funext v
    let finish := Option.map (fun r : Bits (P.receiverCoins n) =>
      (.fallback G (Equiv.refl _) s (Function.update v e r) : Prepared₀))
    rw [show (Option.map (fun p : Position (honestSender P n (G.graph e) (s e)) P n =>
        (.fallback G (Equiv.refl _) s (Function.update v e p.tape) : Prepared₀))) =
          finish ∘ Option.map (fun p => p.tape) by funext p; cases p <;> rfl,
      ← PMF.map_comp,honest_receiver_law,PMF.map_comp]
    apply congrArg (PMF.map · _)
    funext r
    simp [finish,view,Function.comp_apply,screen,Prepared.graph,Prepared.transcripts,hit,honestCommit,relabelGraph,
      Edge.perm,Edge.relabel]

end HonestFallback

private theorem select_map {σ X Y : Type} (F : PrefixExecution.Process σ) (fallback : PMF X)
    (success : ℕ → σ → PMF X) (f : X → Y) (k : ℕ) :
    (SelectedWire.select F fallback success k).map f =
      SelectedWire.select F (fallback.map f) (fun j s => (success j s).map f) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [SelectedWire.select,PMF.map_bind]
    apply congrArg (PMF.bind _)
    funext head
    cases head
    · exact ih
    · simp only [ite_true,PMF.map_bind]
      apply congrArg (PMF.bind _)
      funext prior
      cases prior <;> rfl

/-- Sample the actual generator and the original selected repetition.
Only the live chosen graph edge is routed through the external receiver. -/
def selected (slot : ℕ) : PMF (Option Prepared₀) :=
  (U.generate A n).bind fun s =>
    let G := D.target n s.statement
    SelectedWire.select (U.machines.sampleRun D WireSoundness.verifier A P n s)
      (fallbackRelay U A P n valid G slot) (liveSlot U A P n valid s.statement G slot)
      (SequentialSoundness.logSquaredRounds n)

/-- The selected experiment has the same full joint law as postselecting
the native prepared distribution. No private state has been averaged. -/
theorem selected_eq (slot : ℕ) : selected U D A P n valid slot =
    (before U D A P n).map (screen U A P n valid slot) := by
  rw [selected,before,PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext s
  rw [select_map]
  let G := D.target n s.statement
  change SelectedWire.select _ (fallbackRelay U A P n valid G slot) (liveSlot U A P n valid s.statement G slot) _ = _
  rw [fallbackRelay_eq,fallbackSlot]
  apply congrArg (fun live => SelectedWire.select (U.machines.sampleRun D WireSoundness.verifier A P n s)
    ((fallbackBefore P n G).map (screen U A P n valid slot)) live (SequentialSoundness.logSquaredRounds n))
  funext j st
  exact liveSlot_eq U A P n valid s.statement G slot j st

end
end OwfCommit.NPSelectedWire
