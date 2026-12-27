import OwfCommit.Recording.RepairOperations.Assembly
import OwfCommit.Circuits.MeasuredPrograms.Local
import OwfCommit.Arguments.Initialization.Coins

/-! A single measured word samples an arbitrary number of fair bits,
leaving every sender coordinate unchanged. -/
namespace OwfCommit.RepairOperation

open Matrix ClassicalInteraction MeasuredProgramPlan FiniteGateSet SimulatorCost
open MeasuredProgramLocal (action block)
open InstrumentComposition
open scoped Classical ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
open private OwfCommit.InstrumentComposition.amplitude from OwfCommit.Quantum.InstrumentComposition
open private OwfCommit.ProverInitializationCoins.mass from OwfCommit.Arguments.Initialization.Coins

abbrev coinWord (p c : ℕ) : SharedOpening.Word (2^p) (2^p) where
  env := c
  blank := ⟨fun j => finProdFinEquiv (j,0), fun _ _ h =>
    congrArg Prod.fst (finProdFinEquiv.injective h)⟩
  gates := (pow_add 2 p c) ▸ SimulatorCoinsInitWord.draw (p+c) p c

variable {p c k : ℕ}

theorem coin_block (x : Bits c) :
    block (coinWord p c) x =
      (sample (PMF.uniformOfFintype (Bits c)) (2^p)).kraus x (0 : Fin 1) := by
  have mass : OwfCommit.InstrumentComposition.amplitude ((PMF.uniformOfFintype (Bits c)) x).toReal =
      invSqrtTwo^c := by
    rw [← OwfCommit.ProverInitializationCoins.mass c (basis c x)]
    simp [PMF.uniformOfFintype_apply]
  change _ = OwfCommit.InstrumentComposition.amplitude ((PMF.uniformOfFintype (Bits c)) x).toReal •
    (1 : Operator (2^p))
  rw [mass]
  exact ProverInitializationCoins.amplitude p c (basis c x)

variable {Y : Type} [Fintype Y] [Nonempty Y]
def coins (p k : ℕ) (route : Bits c ≃ Y) : Plan Y (2^p) k :=
  action k (coinWord p c) route

omit [Fintype Y] [Nonempty Y] in
theorem coins_bounded (route : Bits c ≃ Y) (size : c ≤ k) :
    Bounded (coins p k route) 1 := by
  apply MeasuredProgramLocal.bounded _ _ _ (fun _ => rfl) size
  exact (ProverInitializationCoins.length p c).trans size

theorem coins_draw {d : ℕ} (e : Fin d ↪ Fin (2^p)) (route : Bits c ≃ Y) (size : c ≤ k) :
    Draw e (coins p k route) 1 := by
  intro E
  rw [coins, MeasuredProgramLocal.apply _ _ _ size]
  have whole : (∑ b : Bits c, (block (coinWord p c) b)ᴴ * E (route b) * block (coinWord p c) b) =
      ipull (sample (PMF.uniformOfFintype (Bits c)) (2^p)) (fun b => E (route b)) := by
    simp only [coin_block,ipull,sample,Fintype.sum_unique]
  refine (congrArg (fun M : Operator (2^p) => M.submatrix e e) whole).trans ?_
  rw [ipull_sample,ipull_sample,← route.sum_comp]
  ext i j : 1
  simp only [Matrix.submatrix_apply,Matrix.sum_apply,Matrix.smul_apply,
    PMF.uniformOfFintype_apply,Fintype.card_congr route]

end
end OwfCommit.RepairOperation
