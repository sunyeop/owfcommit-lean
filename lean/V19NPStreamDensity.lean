import V19NPStreamWire
import V19NPStreamTerminal

/-! Complete the streaming sender by applying a rectangular preparation
to the live state after its remaining measured graph commitments. -/
namespace OwfCommit.V19NPStreamDensity

open Matrix ClassicalInteraction ArgumentReduction RelationExecution ProverInstruments
open GraphInteraction HamiltonianProtocol NativeSenderOpening V19HeavyParentInstrument
open V19NPStreamSource V19NPOpeningAttack
open ProverResponseLaw (Prepared)
open scoped Classical
noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

open private OwfCommit.NativeSenderOpening.run_finite from NativeSenderOpening
open private OwfCommit.ProverResponseLaw.support_map_finite from ProverResponseLaw
open private OwfCommit.V19NPChallengerWire.tail_unchanged from V19NPChallengerWire

/-- The final Kraus family is determined by classical graph and
controller data, on a register of dimension `d`. -/
abbrev Final (C : Type) (e : ℕ) :=
  (x : Message) → (G : GraphInstance) → ℕ → Commitments G.vertices → C → (d : ℕ) → Preparation d e

/-- The kernel reads the selected transcript from the final graph row. -/
def guardKernel {C : Type} (S : OpeningTest) (slot : ℕ) (last : Final C S.dim) : Final C S.dim :=
  fun x G j rows c d => match (edgeOrder G.vertices)[slot]? with
    | none => V19NPAdaptiveFinish.reject d S.dim
    | some e => (last x G j rows c d).restrict (fun i => S.transcript i = rows e)

variable {K : ReductionModel} {R : Relation} (U : Family R) (D : WitnessPreservingReduction K R)
  (A : U.Program) (P : BitProtocol) (n : ℕ) (valid : PublicStop.Rule)
  (gens : U.Program → ℕ → V19NPGenerator.Generator R) (slot : ℕ)

local notation "Ctrl" => U.Control A n
local notation "Prepared₀" => Prepared (U.machines.Memory A n) P n
local notation "B" => V19NPStreamWire.circuit U D A P n gens slot
local notation "I" => V19NPGenerator.install U gens

variable (S : OpeningTest) (last : Final (U.Control A n) S.dim)

/-- The actual measured suffix retains its quantum register. Its live
report determines which Kraus family acts next. -/
def finish {d : ℕ} (t : Transcript) (o : Option (Frame Ctrl)) : Preparation d S.dim :=
  o.elim (V19NPAdaptiveFinish.reject d S.dim) fun f =>
    V19NPStreamTerminal.compose (V19NPStreamWire.suffix U A P n f t)
      (fun (rows,c) => last f.statement f.graph f.repetition rows c d)

def value : Option Prepared₀ → Operator S.dim
  | some (.live x G j rows ⟨d,c,σ⟩) => (last x G j rows c d).apply σ.density
  | _ => 0

def circuit : Circuit := install B S (finish U A P n S last)

def guardedCircuit : Circuit := install B S (restrictToTranscript B S (finish U A P n S last))

private theorem program_finite {X : Type} {d : ℕ} (Q : Program X d) (ρ : State d) :
    (Q.run ρ).support.Finite := by
  rw [Program.run,V19RecorderInstrument.measured,PMF.map_comp,PMF.support_map]
  exact (Set.toFinite _).image _

private theorem finish_law {d : ℕ} (t : Transcript) (f : Frame Ctrl) (ρ : State d) :
    (finish U A P n S last t (some f)).apply ρ.density =
      V19NPPathMean.mean (V19NPStreamWire.finish U A P n f t ρ) (value U A P n S last) := by
  unfold finish V19NPStreamWire.finish
  simp only [Option.elim_some]
  rw [V19NPStreamTerminal.compose_law,V19NPPathMean.map _ _ _ (program_finite _ _)]
  apply congrArg (V19NPPathMean.mean _)
  funext out
  rcases out with ⟨_ | ⟨rows,c⟩,σ⟩ <;> rfl

private theorem preparedDensity_mean (F : Transcript → (B).Control → Preparation (B).memory S.dim) :
    preparedDensity B S F P n (valid.valid n) = V19NPPathMean.mean (run B P n (valid.valid n))
      (branchDensity B S F P n) := by
  rw [V19NPPathMean.enumerated _ (index B P n (valid.valid n))]
  rfl

/-- The streaming sender's live density is the exact expectation over
its own external wire execution and remaining commitments. -/
theorem preparedDensity_eq_wire :
    preparedDensity B S (finish U A P n S last) P n (valid.valid n) =
      V19NPPathMean.mean (V19NPStreamWire.selected U D A P n valid gens slot) (value U A P n S last) := by
  rw [preparedDensity_mean, V19NPStreamWire.selected, V19NPPathMean.bind]
  · apply congrArg (V19NPPathMean.mean _)
    funext o
    rcases o with _ | p
    · rw [Option.elim_none,V19NPPathMean.pure]; rfl
    · rcases saved : p.control with _ | f
      · simp only [Option.elim_some,saved,Option.elim_none,V19NPPathMean.pure]
        change (finish U A P n S last p.transcript p.control).apply p.state.density = 0
        rw [saved]
        simp [finish,V19NPAdaptiveFinish.reject,Preparation.apply]
      · simp only [Option.elim_some,saved]
        change (finish U A P n S last p.transcript p.control).apply p.state.density = _
        rw [saved]
        exact finish_law U A P n S last p.transcript f p.state
  · exact OwfCommit.NativeSenderOpening.run_finite B P n (valid.valid n) (P.rounds n)
  · rintro (_ | p) _
    · simp [PMF.support_pure]
    · rcases saved : p.control with _ | f
      · simp [saved,PMF.support_pure]
      · simp only [Option.elim_some,saved]
        exact OwfCommit.ProverResponseLaw.support_map_finite _ _ (program_finite _ _)

/-- Read the density on the original selected-wire law. Abort and
fallback give zero under the payoff. -/
theorem preparedDensity_eq_selected (positive : 0 < P.rounds n) :
    preparedDensity B S (finish U A P n S last) P n (valid.valid n) =
      V19NPPathMean.mean (V19NPSelectedWire.selected I D A P n valid slot) (value U A P n S last) := by
  have finite : (V19NPSelectedWire.selected I D A P n valid slot).support.Finite := by
    rw [V19NPSelectedWire.selected_eq]
    exact OwfCommit.ProverResponseLaw.support_map_finite _ _
      (ProverResponseLaw.before_finite I D A P n (gens A n).finite)
  rw [preparedDensity_eq_wire, V19NPStreamWire.selected_law U D A P n valid gens slot positive,
    V19NPPathMean.map _ _ _ finite]
  apply congrArg (V19NPPathMean.mean _)
  funext o
  rcases o with _ | row
  · rfl
  · cases row <;> rfl

private theorem local_frame {d : ℕ} (f : Frame Ctrl) (ρ : State d)
    {j : ℕ} {p : Position (V19NPStreamSender.localSender ρ (V19NPStreamControl.send U A P n) f) P n}
    (h : Reached (V19NPStreamSender.localSender ρ (V19NPStreamControl.send U A P n) f) P n (valid.valid n) j p) :
    p.control = { f with control := p.control.control } := by
  let L := V19NPStreamSender.localSender ρ (V19NPStreamControl.send U A P n) f
  induction h with
  | start => rfl
  | @next j p q before a weight transition ih =>
    let Q : Action Ctrl d := V19NPStreamSource.send U A P n p.control p.transcript p.control.control
    let i : Fin Q.outcomes := a
    have reported : report L P n p j a =
        (Q.report i).map (fun (m,c) => (m,{ p.control with control := c },Q.posterior p.state i)) := by
      change (((Q.report i).map _).map _) = _
      rw [Option.map_map]
      rfl
    change reply L P n (valid.valid n) p (report L P n p j a) = some q at transition
    rw [reported] at transition
    rcases seen : Q.report i with _ | ⟨word,c⟩
    · rw [seen] at transition
      cases transition
    · rw [seen] at transition
      by_cases ok : valid.valid n (exchange L P n p word) = true
      · have eq : (⟨p.tape,exchange L P n p word,{ p.control with control := c },Q.posterior p.state i⟩ :
            Position L P n) = q := Option.some.inj (by simpa [reply,ok] using transition)
        subst q
        change { p.control with control := c } = { f with control := c }
        rw [ih]
      · simp [reply,ok] at transition

private theorem boot_frame {f : Frame Ctrl} {ρ : State (gens A n).memory}
    (present : (some f,ρ) ∈ ((V19NPStreamSource.program U D A P n gens slot).run (gens A n).initial).support) :
    (edgeOrder f.graph.vertices)[slot]? = some f.edge ∧ f.edge ∉ f.remaining := by
  have tagged : some (f,⟨(gens A n).memory,ρ⟩) ∈
      (((V19NPStreamSource.program U D A P n gens slot).run (gens A n).initial).map readout).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨(some f,ρ),present,rfl⟩
  rw [V19NPStreamSource.program_law,PMF.mem_support_map_iff] at tagged
  obtain ⟨o,old,eq⟩ := tagged
  rcases o with _ | q
  · cases eq
  · have same : (fromCheckpoint I D A n q).1 = f := congrArg Prod.fst (Option.some.inj eq)
    subst f
    exact V19NPPreEdge.prior_support I D A P n slot q old

/-- Every surviving position carries the scheduled slot and a strict
suffix of its graph edge order. -/
theorem wire_frame (positive : 0 < P.rounds n) (p : Position B P n)
    (present : some p ∈ (run B P n (valid.valid n)).support) :
    ∃ f : Frame Ctrl, p.control = some f ∧
      (edgeOrder f.graph.vertices)[slot]? = some f.edge ∧ f.edge ∉ f.remaining := by
  let boot := V19NPStreamSource.program U D A P n gens slot
  let σ := (gens A n).initial
  let send := V19NPStreamControl.send U A P n (d := (gens A n).memory)
  have law := V19NPStreamSender.run_eq boot σ send P n (valid.valid n) positive
  change run B P n (valid.valid n) = _ at law
  rw [law,PMF.mem_support_bind_iff] at present
  obtain ⟨⟨o,ρ⟩,initial,live⟩ := present
  rcases o with _ | f
  · simp at live
  · simp only [Option.elim_some,PMF.mem_support_map_iff] at live
    obtain ⟨l,reaches,eq⟩ := live
    rcases l with _ | q
    · cases eq
    · have pq : V19NPStreamSender.position boot σ send P n f ρ q = p := Option.some.inj eq
      refine ⟨q.control,congrArg Position.control pq.symm,?_⟩
      have h := (reached_iff_support _ _ _ _ _ q).mpr reaches
      have scheduled := boot_frame U D A P n gens slot (f := f) (ρ := ρ) initial
      rw [local_frame U A P n valid f ρ h]
      exact scheduled

private theorem suffix_transcript {d : ℕ} (f : Frame Ctrl) (t : Transcript) (ρ : State d)
    (outside : f.edge ∉ f.remaining) (rows : Commitments f.graph.vertices) (c : Ctrl) (σ : State d)
    (arrives : (some (rows,c),σ) ∈ ((V19NPStreamWire.suffix U A P n f t).run ρ).support) :
    rows f.edge = t := by
  let V := U.circuits A P n f.statement f.graph d
  let earlier := Function.update f.earlier f.edge t
  have h : some (rows,c,σ) ∈ (V.toProver.commitEdges P n f.repetition f.remaining earlier (f.control,ρ)).support := by
    rw [← V19NPStreamRounds.edges_law]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨(some (rows,c),σ),arrives,rfl⟩
  have stays := OwfCommit.V19NPChallengerWire.tail_unchanged P n f.repetition f.edge V.toProver
    f.remaining earlier (f.control,ρ) outside h
  simpa [earlier] using stays

private theorem guarded_finish {d : ℕ} (t : Transcript) (ρ : State d) (f : Frame Ctrl)
    (hit : (edgeOrder f.graph.vertices)[slot]? = some f.edge) (outside : f.edge ∉ f.remaining) :
    ((finish U A P n S last t (some f)).restrict (fun i => S.transcript i = t)).apply ρ.density =
      (finish U A P n S (guardKernel S slot last) t (some f)).apply ρ.density := by
  simp only [finish,Option.elim_some]
  rw [V19NPStreamTerminal.compose_restrict,V19NPStreamTerminal.compose_law,V19NPStreamTerminal.compose_law]
  apply V19NPPathMean.congr_support
  intro out mem
  rcases out with ⟨_ | ⟨rows,c⟩,σ⟩
  · rfl
  · have stays := suffix_transcript U A P n f t ρ outside rows c σ mem
    simp only [V19NPStreamTerminal.payoff,Option.elim_some,guardKernel,hit,stays]

/-- The physical transcript guard is exactly the projection using the
selected transcript retained in the final live graph row. -/
theorem guardedPreparedDensity_eq_selected (positive : 0 < P.rounds n) :
    preparedDensity B S (restrictToTranscript B S (finish U A P n S last)) P n (valid.valid n) =
      V19NPPathMean.mean (V19NPSelectedWire.selected I D A P n valid slot)
        (value U A P n S (guardKernel S slot last)) := by
  rw [← preparedDensity_eq_selected U D A P n valid gens slot S (guardKernel S slot last) positive,
    preparedDensity_mean,preparedDensity_mean]
  apply V19NPPathMean.congr_support
  intro o present
  rcases o with _ | p
  · rfl
  · obtain ⟨f,control,hit,outside⟩ := wire_frame U D A P n valid gens slot positive p present
    change ((finish U A P n S last p.transcript p.control).restrict (fun i => S.transcript i = p.transcript)).apply
      p.state.density = (finish U A P n S (guardKernel S slot last) p.transcript p.control).apply p.state.density
    rw [control]
    exact guarded_finish U A P n slot S last p.transcript p.state f hit outside

end
end OwfCommit.V19NPStreamDensity
