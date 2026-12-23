import V19OpeningTerminalScore
import V19OpeningMachineSender

/-! Transport the two opening scores through the measured graph prefix
and suffix to the physical score at the selected terminal row. -/
namespace OwfCommit.V19OpeningTerminalExecution

open ArgumentReduction ClassicalInteraction Filter GraphInteraction HamiltonianProtocol Matrix
open NativeSenderOpening ProverInstruments ProverResponseLaw V19NPOpeningAttack V19NPLocalScoreSum
open V19NPStreamGraphScore
open scoped Classical

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 2000

noncomputable section

open private OwfCommit.V19NPOpeningAttack.installed_score OwfCommit.V19NPOpeningAttack.branchMask
  OwfCommit.V19NPOpeningAttack.mask from V19NPOpeningAttack
open private OwfCommit.V19NPLocalScoreSum.scoreOn_sum OwfCommit.V19NPLocalScoreSum.scoreOn_scale
  OwfCommit.V19NPLocalScoreSum.score_zero from V19NPLocalScoreSum
open private OwfCommit.V19NPStreamGraphScore.stream_finite from V19NPStreamGraphScore
open private OwfCommit.V19NPNativeCompiler.rounds_pos from V19NPNativeCompiler

private theorem guarded_mask (C : Circuit) (S : OpeningTest)
    (finish : Transcript → C.Control → Preparation C.memory S.dim)
    (P : BitProtocol) (n : ℕ) (b : Bool) (o : Option (Position C P n)) :
    OwfCommit.V19NPOpeningAttack.branchMask C S (restrictToTranscript C S finish) P n b o =
      V19NPLocalOpening.screened (fun i => P.verify n (S.transcript i) (S.bit i) (S.witness i)) S.bit b
        (branchDensity C S (restrictToTranscript C S finish) P n o) := by
  ext i j : 1
  rcases o with _ | p
  · cases b <;> simp [OwfCommit.V19NPOpeningAttack.branchMask,branchDensity,V19NPLocalOpening.screened,
      EdgeDephasing.selection,XorHybrid.dephase]
  · by_cases hi : S.transcript i = p.transcript <;> by_cases hj : S.transcript j = p.transcript
    all_goals
      cases b <;> simp [OwfCommit.V19NPOpeningAttack.branchMask,OwfCommit.V19NPOpeningAttack.mask,
        branchDensity,restrictToTranscript,Preparation.restrict_entry,V19NPLocalOpening.screened,
        EdgeDephasing.selection,XorHybrid.dephase,hi,hj,Bool.and_assoc]
    all_goals
      cases S.bit i <;> cases S.bit j <;> simp_all

private theorem installed (C : Circuit) (S : OpeningTest)
    (finish : Transcript → C.Control → Preparation C.memory S.dim)
    (P : BitProtocol) (n : ℕ) (live : Transcript → Bool) (b : Bool) :
    OpeningMixture.score (test (install C S (restrictToTranscript C S finish)) P n live) P n b =
      scoreOn S P n b (preparedDensity C S (restrictToTranscript C S finish) P n live) := by
  rw [OwfCommit.V19NPOpeningAttack.installed_score,V19NPOpeningAttack.preparedDensity,
    OwfCommit.V19NPLocalScoreSum.scoreOn_sum]
  unfold V19MarkedMass.mean
  simp_rw [OwfCommit.V19NPLocalScoreSum.scoreOn_scale]
  exact Finset.sum_congr rfl fun _ _ => congrArg (_ * ·) (congrArg (fun M => (S.effect * M).trace.re)
    (guarded_mask C S finish P n b _))

private theorem score_mean {X : Type} (S : OpeningTest) (P : BitProtocol) (n : ℕ)
    (b : Bool) (μ : PMF X) (f : X → Operator S.dim) (finite : μ.support.Finite) :
    scoreOn S P n b (V19NPPathMean.mean μ f) = scoreMean μ (fun x => scoreOn S P n b (f x)) := by
  let : Fintype μ.support := finite.fintype
  let e : Fin (Fintype.card μ.support) ≃ μ.support := (Fintype.equivFin _).symm
  rw [V19NPPathMean.enumerated μ e,OwfCommit.V19NPLocalScoreSum.scoreOn_sum]
  simp_rw [OwfCommit.V19NPLocalScoreSum.scoreOn_scale]
  rw [← tsum_fintype (L := SummationFilter.unconditional (Fin (Fintype.card μ.support))),
    e.tsum_eq (fun x : μ.support => (μ x.val).toReal * scoreOn S P n b (f x.val))]
  apply tsum_subtype_eq_of_support_subset (s := μ.support)
    (f := fun x : X => (μ x).toReal * scoreOn S P n b (f x))
  intro x nz
  exact (PMF.mem_support_iff _ _).mpr (fun zero => nz (by simp [zero]))

section Uniform

variable {K : ReductionModel} {R : Relation} (U : Family R) (D : WitnessPreservingReduction K R)
  (A : U.Program) (P : BitProtocol) (n : ℕ) (gens : U.Program → ℕ → V19NPGenerator.Generator R)
  (len : ∀ A, ∃ C k : ℕ, ∀ n, (gens A n).width ≤ C*(n+1)^k)
  (valid : PublicStop.Rule)

local notation "count" => V19NPGenerator.slots U gens D len A n

private theorem uniform_score (S : OpeningTest) (last : Fin count → V19NPStreamDensity.Final (U.Control A n) S.dim)
    (positive : 0 < P.rounds n) (b : Bool) :
    OpeningMixture.score (test (V19NPStreamMixture.guardedCircuit U D A P n gens len S
      (V19NPSlotFinish.controller U A P n S last)) P n (valid.valid n)) P n b =
      (count : ℝ)⁻¹ * ∑ s : Fin count,
        scoreMean (V19NPStreamWire.selected U D A P n valid gens s.val) (fun o =>
          scoreOn S P n b (V19NPStreamDensity.value U A P n S (V19NPStreamDensity.guardKernel S s.val (last s)) o)) := by
  rw [V19NPStreamMixture.guardedCircuit,installed,
    V19NPStreamMixture.guardedPreparedDensity_uniform U D A P n gens len valid S _ positive,
    OwfCommit.V19NPLocalScoreSum.scoreOn_scale,OwfCommit.V19NPLocalScoreSum.scoreOn_sum]
  apply congrArg ((count : ℝ)⁻¹ * ·)
  apply Finset.sum_congr rfl
  intro s _
  rw [V19NPSlotFinish.density U D A P n gens valid S last s positive]
  apply score_mean
  rw [V19NPStreamWire.selected_law U D A P n valid gens s.val positive,V19NPSelectedWire.selected_eq,
    PMF.map_comp,PMF.support_map]
  exact (ProverResponseLaw.before_finite (V19NPGenerator.install U gens) D A P n (gens A n).finite).image _

end Uniform

open V19SharedOpeningProgram

section Machine

set_option allowUnsafeReducibility true in
attribute [local reducible] V19NPGenerator.install V19SharedOpeningProgram.uniformFamily
  ProverInstruments.Family.machines

variable {K : ReductionModel} {R : Relation} {d : ℕ → ℕ} {F : NativeTargetHash.Family}
  (D : WitnessPreservingReduction K R) (key : V19Grid.KeyWire F) (f : FunctionFamily d)
  (A : Program R) (n : ℕ)

local notation "U" => uniformFamily R
local notation "gen" => @uniformGenerators R
local notation "len" => @uniformGenerator_polynomial R
local notation "wire" => V19PublicTheorem.protocol key f
local notation "rule" => V19Abort.rule key f
local notation "fam" => V19NPGenerator.install (uniformFamily R) uniformGenerators
local notation "count" => V19NPGenerator.slots U gen D len A n
local notation "bits" => (sourcePhysical A.toHardware n).memoryBits
local notation "W" => V19UniformOpeningReduction.widths (d := d) key A n
local notation "workspace" => uniformWorkspace A n
local notation "B" => V19NPRowRegister.bounded (V19NPRowCodec.address (W).codec)
    (V19NPEncodedProgram.rowWidth U D gen len key f A n W)
local notation "T" => V19NPResponseCapacity.register fam A wire n B (workspace).responseBits
local notation "S" => V19NPRegisteredOpening.shared fam A wire n T count
local notation "reg" => V19NPRegisteredOpening.circuit U A n T D gen len key f
local notation "live" => V19UniformPublicStop.live key f wire n

/-- Score one suffix outcome on the addressed terminal. The checked
reached-row dimension always selects the physical branch on live paths. -/
def terminal {m : ℕ} (s : Fin m) (measure : Bool) :
    Option (Prepared ((fam).machines.Memory A n) wire n) → ℝ
  | some (.live x G j t ⟨width,c,ρ⟩) =>
    if dim : width = 2^bits then
      V19OpeningTerminalScore.score A wire n bits x G j t c s measure (dim ▸ ρ : State (2^bits)).density
    else 0
  | _ => 0

private theorem row_dim (r : V19NPReachableRows.Row Message)
    (h : r ∈ V19NPReachableRows.table U D A wire n gen) : r.dim = 2^bits := by
  obtain ⟨sample,generated,_,_,_,_,_,_,row⟩ :=
    V19NPCodecBounds.original_commit U D A wire n gen r h
  exact ((congrArg V19NPReachableRows.Row.dim row).trans
    (V19NPEncodedProgram.generated_dimension (gen A n) sample generated))

private theorem terminal_eq (s : Fin count) (measure : Bool)
    (o : Option (Prepared ((fam).machines.Memory A n) wire n))
    (reached : o ∈ (V19NPStreamWire.selected U D A wire n rule gen s.val).support) :
    scoreOn S wire n measure
        (V19NPStreamDensity.value U A wire n S (V19NPStreamDensity.guardKernel S s.val
          (V19NPRegisteredOpening.terminal fam A wire n T s)) o) =
      terminal key f A n s measure o := by
  rcases o with _ | row
  · exact OwfCommit.V19NPLocalScoreSum.score_zero ..
  cases row with
  | fallback => exact OwfCommit.V19NPLocalScoreSum.score_zero ..
  | abort => exact OwfCommit.V19NPLocalScoreSum.score_zero ..
  | «live» x G j t data =>
    obtain ⟨width,c,ρ⟩ := data
    have rounds := OwfCommit.V19NPNativeCompiler.rounds_pos key f n
    let row : V19NPReachableRows.Row Message := ⟨x,G,j,t,c,width⟩
    have member := V19NPReachableRows.mem_live U D A wire n gen rule rounds s.val x G j t c ρ reached
    obtain ⟨edge,hit⟩ := V19NPReachableRows.edge_live U D A wire n gen rule rounds s.val x G j t c ρ reached
    have dim : width = 2^bits := row_dim D key f A n row member
    have bounds : V19NPEncodedProgram.Bounds U D gen key f A n W :=
      uniformCodecBounds (D := D) key f A n (V19HonestReplyWidth.bound key d n)
      (fun r t m _ _ => V19HonestReplyWidth.reply_length key f n r t m)
    have admitted := V19NPEncodedProgram.covers U D gen len key f A n W bounds row member
    have fits := uniformReachedFits (D := D) key f A n W row member admitted
    have allowed := V19NPResponseCapacity.fits_of_reached fam A wire n B (workspace).responseBits row admitted fits
    subst width
    simpa only [V19NPStreamDensity.value,terminal,dite_eq_left rfl,dite_true] using
      (V19OpeningTerminalScore.guarded_score A wire n bits x G j t c T s measure ρ allowed edge hit)

/-- Both full experiments of the serialized opening sender average the
physical terminal score on the original measured boot, live prefix and
suffix, with the independent uniform slot and all original abort mass. -/
theorem machine_score (measure : Bool) :
    V19OpeningAdvantage.score key f (V19OpeningMachineSender.circuit A n D key f) n measure =
      (count : ℝ)⁻¹ * ∑ s : Fin count, scoreMean
        (V19NPStreamWire.selected U D A wire n rule gen s.val) (terminal key f A n s measure) := by
  have same := (V19OpeningMachineSender.score A n D key f measure).trans
    ((V19OpeningCoinTerminal.circuit_score U A n T D gen len key f measure).trans
      (V19NPStreamFailure.circuit_score U A n T D gen len key f measure))
  refine same.trans ?_
  rw [V19UniformPublicStop.stopping]
  refine (uniform_score U D A wire n gen len rule S (V19NPRegisteredOpening.terminal fam A wire n T)
    (OwfCommit.V19NPNativeCompiler.rounds_pos key f n) measure).trans ?_
  apply congrArg ((count : ℝ)⁻¹ * ·)
  apply Finset.sum_congr rfl
  intro s _
  exact scoreMean_congr _ _ _ (terminal_eq D key f A n s measure)

/-- Evaluate the old source scores on the measured wire law with the
addressed terminal experiments. -/
def evaluatedScore (measure : Bool) : ℝ :=
  (count : ℝ)⁻¹ * ∑ s : Fin count, scoreMean
    (V19NPStreamWire.selected U D A wire n rule gen s.val) (terminal key f A n s measure)

theorem compiles_iff (J : Interpreter) : V19OpeningMachineSender.Compiles D key f J ↔
    ∀ (C : Program R) t, ∃ u : J.Program, ∀ᶠ m in atTop,
      evaluatedScore D key f C m false ≤ V19OpeningAdvantage.score key f (J.circuit wire u m) m false + inversePower m t ∧
      V19OpeningAdvantage.score key f (J.circuit wire u m) m true ≤ evaluatedScore D key f C m true + inversePower m t := by
  simp only [V19OpeningMachineSender.Compiles,machine_score,evaluatedScore]

end Machine
end
end OwfCommit.V19OpeningTerminalExecution
