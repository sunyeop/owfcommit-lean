import V19CHVAdaptiveComparison
import V19CHVPublicProgramScore

/-! Direct acceptance-score equality of the actual public-history and
native CHV Programs, with the public bank initialized to blank. -/
namespace OwfCommit.V19CHVProgramEquivalence

open Matrix ClassicalInteraction InteractiveHashing V19HeavyParentInstrument
open V19CHVGlobalPadding V19CHVScheduleComparison
open scoped Classical
noncomputable section

attribute [local instance] nodeFintype
set_option quotPrecheck false

open private OwfCommit.SourceRootReadout.trace_extended_mul from SourceRootReadout

/-- The native Program tests successful reports and gives abort zero
score. The unit reference is left unchanged. -/
def nativeTerminal {d n k : ℕ} {Q : Type} (T : PublicTranscript n k × Q → Operator d) :
    Test (Option (PublicTranscript n k × Q)) d 1
  | none => 0
  | some out =>
    { toFun := fun ρ => (extendReference d 1 (T out) * ρ).trace
      map_add' := fun ρ σ => by simp only [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c ρ => by simp only [Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply] }

theorem nativeTerminal_restrict {d n k : ℕ} {Q : Type} (T : PublicTranscript n k × Q → Operator d) :
    V19CHVNativeSchedule.nativeTest (nativeTerminal T) =
      fun out => V19CHVAdaptiveComparison.linearScore (T out) := by
  funext out
  apply LinearMap.ext
  intro ρ
  change (extendReference d 1 (T out) * SourceRootReadout.unitReference ρ).trace = (T out * ρ).trace
  have reduced : SourceRootReadout.reduced (SourceRootReadout.unitReference ρ) = ρ := by
    ext i j : 1
    simp [SourceRootReadout.reduced, SourceRootReadout.unitReference]
  rw [OwfCommit.SourceRootReadout.trace_extended_mul,reduced]

variable {d : ℕ} {Q : Type} (P : (pos w : ℕ) → Q → Bits w → Program (Option (Bool × Q)) d)
    {r k p : ℕ} {q : Q}

/-- Prepare the same input operator on the public bank with all tag
slots blank. This embedding is linear on unnormalized operators. -/
def publicInput (ρ : Operator d) : JointOperator (Fintype.card (Global P r k p q)) 1 :=
  V19CHVPublicProgramScore.input P
    (V19CHVBranchTransport.embed (V19CHVRetainedTag.bankInjection P (fun _ => 0)) ρ)

variable (η : ℝ) (hp : 0 < η) (hu : η ≤ 1/2)
  (T : PublicTranscript r k × Q → Operator d)

local notation "publicNodes" => V19CHVPublicProgramScore.node P (r := r) (k := k) (p := p) (q := q) η hp hu
local notation "nativeNodes" => V19CHVNativeSchedule.nodes P η hp hu
local notation "publicTest" => V19CHVPublicProgramScore.terminalTest P (r := r) (k := k) (p := p) (q := q)
  (V19CHVHistoryEffect.terminal P T)

/-- Equality of the actual Program scores for each fixed CHV plan.
The input and terminal operators need no positivity or trace hypotheses. -/
theorem branch (choice : Fin (r+1)) (y : Bits (k+r)) (ρ : Operator d) :
    score (V19CHVIdealStrategy.branch publicNodes r k p choice y []) publicTest
      (publicInput P (r := r) (k := k) (p := p) (q := q) ρ) =
    score (V19CHVIdealStrategy.branch nativeNodes r k p choice y q) (nativeTerminal T)
      (SourceRootReadout.unitReference ρ) := by
  rw [publicInput,V19CHVPublicProgramScore.branch_score,V19CHVAdaptiveComparison.branch]
  rw [← nativeTerminal_restrict]
  exact V19CHVNativeSchedule.branchScore_eq P η hp hu r k p choice y q (nativeTerminal T) rfl ρ

/-- Equality of the actual Program scores when CHV samples its plan
uniformly, from any sender input operator. -/
theorem choose (y : Bits (k+r)) (ρ : Operator d) :
    score (V19CHVIdealStrategy.choose publicNodes r k p y []) publicTest
      (publicInput P (r := r) (k := k) (p := p) (q := q) ρ) =
    score (V19CHVIdealStrategy.choose nativeNodes r k p y q) (nativeTerminal T)
      (SourceRootReadout.unitReference ρ) := by
  rw [publicInput,V19CHVPublicProgramScore.choose_score,V19CHVAdaptiveComparison.choose]
  rw [← nativeTerminal_restrict]
  exact V19CHVNativeSchedule.chooseScore_eq P η hp hu r k p y q (nativeTerminal T) rfl ρ

end
end OwfCommit.V19CHVProgramEquivalence
