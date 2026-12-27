import OwfCommit.Arguments.Initialization.Script
import OwfCommit.Arguments.Provers.ApproximatePrefix
import OwfCommit.Arguments.Provers.StreamGraphScore

/-! Fine path products for a measured script. Taking the score before
normalizing each branch gives an exact sum, including zero-weight paths. -/
namespace OwfCommit.TerminalCircuitPaths

open ClassicalInteraction Matrix ProverInstruments
open ProverInitializationScript (Script History probe label)
open SimulationBranchTree (traces)
open AdaptivePath (Tree)
open PreKeyInstrument (measured)
open NPStreamGraphScore (scoreMean)
open MeasuredGateError (kraus)
open SourceStopExecution.Quantum (law posterior posterior_weight)
open scoped Classical
noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 2200

open private OwfCommit.NPApproximatePrefix.mean_map OwfCommit.NPApproximatePrefix.mean_pure
  OwfCommit.NPApproximatePrefix.mean_bind from OwfCommit.Arguments.Provers.ApproximatePrefix
open private OwfCommit.ProverResponseLaw.support_bind_finite from OwfCommit.Arguments.Graph.ProverResponseLaw

variable {X : Type} {d k : ℕ} (A : Script d k X)
local notation "K[" W "," i "]" => kraus d (2^SharedOpening.Word.env W) (SharedOpening.Word.columns W) i
local notation "tr" => traces A.plan

theorem finite (n : ℕ) (h : History k) (ρ : State d) : (A.runAt n h ρ).support.Finite := by
  induction n generalizing h ρ with
  | zero => simp [Script.runAt,PMF.support_pure]
  | succ n ih =>
    rw [Script.runAt]
    cases A.word h with
    | none => exact ih ..
    | some W =>
      apply OwfCommit.ProverResponseLaw.support_bind_finite
      · rw [measured,PMF.support_map]
        exact (Set.toFinite _).image _
      · exact fun _ => ih ..

theorem posterior_eq (W : SharedOpening.Word d d) (ρ : State d) (i : Fin (2^W.env)) :
    (law (probe W) ρ i).toReal • (posterior (probe W) ρ i).density =
      K[W,i] * ρ.density * (K[W,i])ᴴ := by
  rw [posterior_weight]
  change (∑ _ : Fin 1, K[W,i] * ρ.density * (K[W,i])ᴴ) = _
  rw [Fintype.sum_unique]

theorem mean_bind {Y : Type} (μ : PMF X) (ν : X → PMF Y) (f : Y → ℝ)
    (base : μ.support.Finite) (more : ∀ x, (ν x).support.Finite) :
    scoreMean (μ.bind ν) f = scoreMean μ (fun x => scoreMean (ν x) f) :=
  OwfCommit.NPApproximatePrefix.mean_bind _ _ _ base (fun x _ => more x)

theorem mean_probe (W : SharedOpening.Word d d) (ρ : State d)
    (f : Fin (2^W.env) × State d → ℝ) :
    scoreMean (measured (probe W) ρ) f =
      ∑ i : Fin (2^W.env), (law (probe W) ρ i).toReal * f (i,posterior (probe W) ρ i) := by
  refine (OwfCommit.NPApproximatePrefix.mean_map _ _ _ (Set.toFinite _)).trans ?_
  exact tsum_fintype _

variable (f : X → Operator d → ℝ)

def pathScore (T : Tree (History k) d) (σ : Operator d) (p : T.Path) : ℝ :=
  f (A.value (T.outcome p)) (T.product p * σ * (T.product p)ᴴ)

theorem scores (scale : ∀ x (r : ℝ) σ, f x (r • σ) = r * f x σ)
    (n : ℕ) (h : History k) (ρ : State d) :
    scoreMean (A.runAt n h ρ) (fun y => f y.1 y.2.density) =
      ∑ p : (tr n h).Path, pathScore A f (tr n h) ρ.density p := by
  induction n generalizing h ρ with
  | zero =>
    rw [Script.runAt,traces]
    refine (OwfCommit.NPApproximatePrefix.mean_pure _ _).trans ?_
    change f (A.value h) ρ.density = ∑ _ : Unit, f (A.value h) (1 * ρ.density * (1 : Operator d)ᴴ)
    simp
  | succ n ih =>
    rw [Script.runAt,traces]
    rw [show A.plan.word h = A.word h from rfl]
    cases A.word h with
    | none => exact ih ..
    | some W =>
      rw [mean_bind _ _ _ (by rw [measured,PMF.support_map]; exact (Set.toFinite _).image _)
        (fun _ => finite A ..),mean_probe]
      let T := fun i : Fin (2^W.env) => tr n (h ++ [label k i])
      let N := Tree.step (kraus d (2^W.env) W.columns) T
      change _ = ∑ p : (i : Fin (2^W.env)) × (T i).Path, pathScore A f N ρ.density p
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro i _
      rw [ih,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      let M := (T i).product p
      let v := A.value ((T i).outcome p)
      change (law (probe W) ρ i).toReal * f v (M * (posterior (probe W) ρ i).density * Mᴴ) =
        f v (M * K[W,i] * ρ.density * (M * K[W,i])ᴴ)
      rw [← scale,← Matrix.smul_mul,← Matrix.mul_smul,posterior_eq,Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]

end
end OwfCommit.TerminalCircuitPaths
