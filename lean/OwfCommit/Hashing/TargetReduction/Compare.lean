import OwfCommit.Hashing.TargetReduction.Draw
import OwfCommit.Hashing.TargetReduction.Experiment

/-! A pointwise event approximation of the classical response gives the same additive error after one query. Invalid selector strings in the ideal experiment contribute zero. -/
namespace OwfCommit.TargetReductionCompare

open Filter TargetReductionMean TargetReductionTape
open TargetReductionPacket (family selector)
open TargetReductionDraw (run program)
open TargetReductionExperiment (test procedure success)
open LengthPreservingHashEndpoint (Instance)
open LengthPreservingHashRead (observe)
open FairTapeMachine (Code append)
open UniformInverter (backend)
open PendingSelection (paddedTrial select decodePosition)
open PermutationDecoder (binary)
open scoped ENNReal
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

theorem average {X : Type} [Fintype X] [Nonempty X] {f g : X → ℝ} {e : ℝ}
    (h : ∀ x, f x ≤ g x + e) : avg f ≤ avg g + e := by
  simpa only [avg_add,avg_const] using avg_mono h

variable (L : Instance)

abbrev Response (n : ℕ) :=
  Bits (keys L n) → Bits (data L n) → PMF (Option (Bits (data L n)))

def Close (P : Code backend (query L)) (n : ℕ) (A : Response L n) (e : ℝ) : Prop :=
  ∀ (k : Bits (keys L n)) (x : Bits (data L n)) (t : Option (Bits (data L n)) → Bool),
    (((A k x).map t) true).toReal ≤
      (((observe P n (data L n) (append k x)).map t) true).toReal + e

variable {P : Code backend (query L)} {n : ℕ} {A : Response L n} {e : ℝ}

theorem simulation (ok : Close L P n A e) (he : 0 ≤ e) (y : Bits (L.v n)) :
    (((procedure (family (L.g n) n) (selector (L.v n) n) A y).map
      (test (L.g n) y)) true).toReal ≤
    (((run L P n y).map (test (L.g n) y)) true).toReal + e := by
  rw [procedure,run,PMF.map_bind,PMF.map_bind,uniform_real,uniform_real]
  apply average
  intro x
  rw [paddedTrial,select,PMF.bind_map,PMF.map_bind,PMF.map_bind,uniform_real,uniform_real]
  apply average
  intro z
  by_cases h : (binary _ z).val < positions L n
  · have eq : decodePosition (positions L n) (binary _ z) = some (pick L n z) := by
      simp only [decodePosition,pick,h,↓reduceDIte]
    simp only [Function.comp_apply,eq,Option.elim_some]
    rw [TargetReductionExperiment.query,PMF.map_bind,PMF.map_bind,uniform_real,uniform_real]
    apply average
    intro k
    rw [PMF.map_comp,PMF.map_comp]
    exact ok _ x _
  · have eq : decodePosition (positions L n) (binary _ z) = none := by
      simp only [decodePosition,h,↓reduceDIte]
    simp only [Function.comp_apply,eq,Option.elim_none,PMF.pure_map,test]
    rw [show (PMF.pure false) true = 0 by simp,ENNReal.toReal_zero]
    exact add_nonneg ENNReal.toReal_nonneg he

theorem same_test (y : Bits (L.v n)) :
    LengthPreservingHashGame.test L.g n y = test (L.g n) y := by
  funext a
  cases a <;> rfl

theorem comparison (P : Code backend (query L)) :
    ∃ R : Code backend L.v, ∀ n (A : Response L n) e, Close L P n A e → 0 ≤ e →
      (success (family (L.g n) n) (L.g n) (selector (L.v n) n) A).toReal ≤
        (LengthPreservingHashGame.success L.g R n).toReal + e := by
  obtain ⟨R,eq⟩ := program L P
  refine ⟨R,fun n A e ok he => ?_⟩
  rw [success,LengthPreservingHashGame.success,uniform_real,uniform_real]
  apply average
  intro x
  rw [eq,same_test]
  exact simulation L ok he _

end
end OwfCommit.TargetReductionCompare
