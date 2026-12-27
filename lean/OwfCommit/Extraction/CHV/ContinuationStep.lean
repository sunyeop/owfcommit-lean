import OwfCommit.Extraction.CHV.PublicHistoryTrace
import OwfCommit.Extraction.CHV.PublicOutcomeSum
import OwfCommit.Recording.SourceRootReadout

/-! A sector-preserving continuation can score the public binary branch
against the sum of the corresponding native fine branches. -/
namespace OwfCommit.CHVContinuationStep

open ClassicalInteraction Matrix HeavyParentInstrument CHVGlobalPadding
open CHVHistoryRouter CHVBranchTransport CHVRetainedTag CHVFullSpaceNode
open CHVPublicFineRead CHVPublicHistoryTrace CHVAbsorbingHistory
open scoped Classical ComplexOrder MatrixOrder Kronecker

noncomputable section

attribute [local instance] nodeFintype
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

section Trace

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

/-- Pull a continuation test back along a rectangular embedding. -/
def pullback (E : Matrix B B ℂ) (J : Matrix B A ℂ) : Matrix A A ℂ := Jᴴ * E * J

theorem trace_embed (E : Matrix B B ℂ) (J : Matrix B A ℂ) (ρ : Matrix A A ℂ) :
    (E * embed J ρ).trace = (pullback E J * ρ).trace := by
  simpa only [embed, pullback, Matrix.mul_assoc] using Matrix.trace_mul_comm (E * J * ρ) Jᴴ

private def unitIndices (A : Type) : A × Fin 1 ≃ A where
  toFun := Prod.fst
  invFun a := (a, 0)
  left_inv _ := Prod.ext rfl (Subsingleton.elim _ _)
  right_inv _ := rfl

private def withUnit (M : Matrix A B ℂ) : Matrix (A × Fin 1) (B × Fin 1) ℂ :=
  M.submatrix (unitIndices A) (unitIndices B)

omit [Fintype A] [Fintype C] in
private theorem withUnit_mul (L : Matrix A B ℂ) (M : Matrix B C ℂ) :
    withUnit (L * M) = withUnit L * withUnit M :=
  (Matrix.submatrix_mul_equiv L M (unitIndices A) (unitIndices B) (unitIndices C)).symm

omit [Fintype A] [Fintype B] in
private theorem withUnit_ref (M : Matrix A B ℂ) : withRef 1 M = withUnit M := by
  ext i j : 1
  have u : (1 : Operator 1) i.2 j.2 = 1 := by
    rw [Subsingleton.elim j.2 i.2, Matrix.one_apply_eq]
  simp [withRef, withUnit, unitIndices, u]

omit [Fintype B] in
private theorem withUnit_embed (J : Matrix B A ℂ) (ρ : Matrix A A ℂ) :
    embed (withRef 1 J) (withUnit ρ) = withUnit (embed J ρ) := by
  rw [withUnit_ref]
  simp only [embed, withUnit_mul]
  rfl

private theorem withUnit_trace (M : Matrix A A ℂ) : (withUnit M).trace = M.trace :=
  (unitIndices A).sum_comp (fun i => M i i)

private def traceScore (E : Matrix A A ℂ) : Matrix A A ℂ →ₗ[ℂ] ℂ :=
  Matrix.traceLinearMap (n := A) (R := ℂ) (α := ℂ) ∘ₗ LinearMap.mulLeft ℂ E

private theorem traceScore_unit (E ρ : Matrix A A ℂ) :
    traceScore (withUnit E) (withUnit ρ) = (E * ρ).trace := by
  change (withUnit E * withUnit ρ).trace = _
  rw [← withUnit_mul, withUnit_trace]

end Trace

variable {d : ℕ} {Q : Type} (P : (pos w : ℕ) → Q → Bits w → Program (Option (Bool × Q)) d)
  {r k p : ℕ} {q : Q}

local notation "W" => Slot P r k p q
local notation "G" => Global P r k p q

open private OwfCommit.CHVIdealStrategy.weight OwfCommit.CHVIdealStrategy.count
  OwfCommit.CHVIdealStrategy.stepKraus from OwfCommit.Extraction.CHV.IdealStrategy

/-- The Rewind Kraus operator indexed by the sampled row and coin. -/
def binaryKraus {w : ℕ} (history : Transcript) (η : ℝ) (y : Bits (w+1))
    (h : Bits w) (coin : Bool) : Matrix G G ℂ :=
  Real.sqrt (OwfCommit.CHVIdealStrategy.weight η coin / OwfCommit.CHVIdealStrategy.count w) •
    (CHVPublicResponse.read P history (xor (CHVIdealStrategy.want y h) coin) *
      publicGate P history (InteractiveHashing.encodeRow (p+history.length) h) *
      (CFC.sqrt (CHVPublicResponse.gram P history (p+history.length) η y))⁻¹)

/-- Store the native workspace tag in the current slot. -/
def postBank (bank : Bank W) (n : Node P r k p q) (s : Workspace (nodeRows P n)) : Bank W :=
  Function.update bank (depth P n) (slotEmbedding P r k p q n s)

theorem occupied_postBank (bank : Bank W) (n : Node P r k p q) (s : Workspace (nodeRows P n)) :
    occupied P n (fun i => bank i.1) s = bankInjection P (postBank P bank n s) := by
  have spectators : (fun i : {i : Fin r // i ≠ depth P n} => bank i.1) =
      (fun i : {i : Fin r // i ≠ depth P n} => postBank P bank n s i.1) := by
    funext i
    simp [postBank, Function.update_of_ne i.2]
  rw [spectators]
  exact occupied_bank P n (postBank P bank n s) s (by simp [postBank])

variable (bank : Bank (Slot P r k p q)) (walk : Walk P r k p q)

local notation "n₀" => (visited P walk)
local notation "L₀" => (nodeRows P n₀)
local notation "site₀" => (location P r k p q n₀)
local notation "depth₀" => (depth P n₀)
local notation "u₀" => (fun i => bank i.1 : Rest W depth₀)
local notation "H₀" => (transcript P walk)
local notation "J₀" => (bankInjection P bank)
local notation "branch" => SourceRootReadout.branchOperator

private theorem nativeInput_unit (blank : bank depth₀ = 0) (ρ : Operator d) :
    nativeInput P n₀ u₀ (SourceRootReadout.unitReference ρ) = withUnit (embed J₀ ρ) := by
  change embed (withRef 1 (nativeInjection P r k p q n₀ u₀))
    (embed (withRef 1 (initRegister L₀)) (withUnit ρ)) = _
  rw [embed_embed]
  simp only [withRef, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  change embed (withRef 1 (occupied P n₀ u₀ none)) (withUnit ρ) = _
  rw [occupied_bank P n₀ bank none (by simpa using blank), withUnit_embed]

/-- Score one public Rewind branch after the rest of the interaction.
The continuation effect may depend on the retained bank. -/
theorem rewind_trace (encoded : Encoded P bank (Context.initial P) walk) (blank : bank depth₀ = 0)
    (η : ℝ) (hp : 0 < η) (hu : η ≤ 1/2) (y : Bits ((site₀).width+1)) (h : Bits (site₀).width) (coin : Bool)
    (E : Matrix G G ℂ) (ρ : Operator d) (keep : ∀ v, Sectorwise (tagged P depth₀ v) E) :
    (E * embed (binaryKraus P H₀ η y h coin) (embed J₀ ρ)).trace =
      ∑ s : Workspace L₀, (pullback E (bankInjection P (postBank P bank n₀ s)) *
        branch (finishRow L₀ (rewind L₀ η hp hu y)).instrument ⟨h,coin,s⟩ ρ).trace := by
  have refinedTrace := public_refined_trace P H₀ (site₀).pos depth₀ η y h coin E (embed J₀ ρ) keep
  rw [(CHVPublicInstrument.routed_coordinates P walk).1] at refinedTrace
  change (∑ v : W depth₀, (E * embed (refined P H₀ (p+(H₀).length) depth₀ v η y h coin)
      (embed J₀ ρ)).trace) = (E * embed (binaryKraus P H₀ η y h coin) (embed J₀ ρ)).trace at refinedTrace
  have sum := CHVPublicOutcomeSum.rewind_report_sum P bank walk encoded η hp hu y h coin
    (SourceRootReadout.unitReference ρ) (fun _ => traceScore (withUnit E))
  simp only [nativeInput_unit P bank walk blank, SourceRootReadout.unitReference_branch] at sum
  change (∑ v : W depth₀, traceScore (withUnit E)
      (embed (withRef 1 (refined P H₀ (site₀).pos depth₀ v η y h coin)) (withUnit (embed J₀ ρ)))) =
    ∑ s : Workspace L₀, traceScore (withUnit E) (embed (withRef 1 (occupied P n₀ u₀ s))
      (withUnit (branch (finishRow L₀ (rewind L₀ η hp hu y)).instrument ⟨h,coin,s⟩ ρ))) at sum
  simp only [withUnit_embed, traceScore_unit] at sum
  rw [(CHVPublicInstrument.routed_coordinates P walk).1] at sum
  rw [← refinedTrace, sum]
  simp only [trace_embed, occupied_postBank]

/-- A successful Record outcome stays in the full register until the
public Rewind finishes. The same continuation scores its native switch. -/
theorem switch_trace (encoded : Encoded P bank (Context.initial P) walk) (blank : bank depth₀ = 0)
    (η : ℝ) (hp : 0 < η) (hu : η ≤ 1/2) (z : Bits ((site₀).width+1)) (h : Bits (site₀).width) (coin : Bool)
    (E : Matrix G G ℂ) (ρ : Operator d) (keep : ∀ v, Sectorwise (tagged P depth₀ v) E) :
    (E * embed (binaryKraus P H₀ η z h coin)
      (embed (recordKraus P H₀ η hp hu (some z)) (embed J₀ ρ))).trace =
      ∑ s : Workspace L₀, (pullback E (bankInjection P (postBank P bank n₀ s)) *
        branch (finishRow L₀ (CHVFullSpaceNode.switch L₀ η hp hu)).instrument ⟨some z,⟨h,coin,s⟩⟩ ρ).trace := by
  let σ := embed (recordKraus P H₀ η hp hu (some z)) (embed J₀ ρ)
  have refinedTrace := public_refined_trace P H₀ (p+(H₀).length) depth₀ η z h coin E σ keep
  change (∑ v : W depth₀, (E * embed (refined P H₀ (p+(H₀).length) depth₀ v η z h coin) σ).trace) =
    (E * embed (binaryKraus P H₀ η z h coin) σ).trace at refinedTrace
  have sum := CHVPublicOutcomeSum.switch_report_sum P bank walk encoded η hp hu z h coin
    (SourceRootReadout.unitReference ρ) (fun _ => traceScore (withUnit E))
  dsimp only at sum
  simp only [nativeInput_unit P bank walk blank, SourceRootReadout.unitReference_branch, withUnit_embed] at sum
  change (∑ v : W depth₀, traceScore (withUnit E)
      (withUnit (embed (refined P H₀ (p+(H₀).length) depth₀ v η z h coin) σ))) =
    ∑ s : Workspace L₀, traceScore (withUnit E) (embed (withRef 1 (occupied P n₀ u₀ s))
      (withUnit (branch (finishRow L₀ (CHVFullSpaceNode.switch L₀ η hp hu)).instrument ⟨some z,⟨h,coin,s⟩⟩ ρ))) at sum
  simp only [withUnit_embed, traceScore_unit] at sum
  rw [← refinedTrace, sum]
  simp only [trace_embed, occupied_postBank]

end
end OwfCommit.CHVContinuationStep
