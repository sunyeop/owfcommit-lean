import OwfCommit.Circuits.RowSynthesis.History

/-! Concrete chronological lists for a clean-block transform. The
reversals use the actual addressed steps of the forward calculation.
No assumption is imposed on the rejected amplitudes. -/
namespace OwfCommit.RowSynthesisClean

open Matrix SimulatorCost VerifierInputWalk RowSynthesisBank RowSynthesisHadamard
open RowSynthesisPorts RowSynthesisProbe RowSynthesisRepeat RowSynthesisMark
open RowSynthesisHistory
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000

variable {A B Z : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
   [Fintype Z] [DecidableEq Z] {p n : ℕ}

structure Code (p n : ℕ) where
  prepare : Steps p
  test : Fin n → Steps p
  grid : Steps p
  phase : Steps p

namespace Code

def forward (C : Code p n) := C.prepare ++ sequence C.test ++ C.grid

def word (C : Code p n) := C.forward ++ C.phase ++ backward C.forward

theorem length (C : Code p n) :
    C.word.length = 2*(C.prepare.length + (∑ i, (C.test i).length) + C.grid.length) +
      C.phase.length := by
  have e : (sequence C.test).length = ∑ i, (C.test i).length := by
    simp [RowSynthesisHistory.sequence,List.length_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_def]
  simp only [word,forward,List.length_append,backward,List.length_map,List.length_reverse,e]
  omega

end Code

structure Realizes (C : Code p n) (E : Matrix (Space p) B ℂ) (U : Matrix A A ℂ)
    (K : Matrix A B ℂ) (sign : Bits n → Z → Bool) where
  probe : Bits n → Matrix (Space p) A ℂ
  view : Z → Matrix (Space p) (A × Bits n) ℂ
  iso : (ports view)ᴴ * ports view = 1
  start : Moves C.prepare E (probe (zero n)) K
  tests : Tests (walk U K) probe C.test
  share : Moves C.grid (ports probe) (ports view) (RowSynthesisBank.fair (A × Bits n) Z)
  phase : Moves C.phase (ports view) (ports view) (mark A sign)

namespace Realizes

variable {C : Code p n} {E : Matrix (Space p) B ℂ} {U : Matrix A A ℂ}
    {K : Matrix A B ℂ} {sign : Bits n → Z → Bool}
    (R : Realizes C E U K sign)

omit [DecidableEq B] in
theorem action :
    Moves C.forward E (ports R.view) (enter (walk U K) K n Z) := by
  have h := (R.start.thenDo (move _ R.tests)).thenDo R.share
  rw [enter,Matrix.mul_assoc _ (probes _ _),repeat_blank,Matrix.mul_assoc]
  exact h

include R in
omit [DecidableEq B] in
theorem compression :
    Eᴴ * run C.word * E = transform U K (mean sign) := by
  have forward := R.action
  have phase := R.phase
  unfold Moves at forward phase
  let V := ports R.view
  let W := walk U K
  let T := enter W K n Z
  have a : run C.forward * E = V*T := forward
  have b : run C.phase * V = V * mark A sign := phase
  have v : Vᴴ * V = 1 := R.iso
  calc
    _ = (run C.forward * E)ᴴ * run C.phase * (run C.forward * E) := by
      simp only [Code.word,run_append,run_backward,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = Tᴴ * mark A sign * T := by
      rw [a, Matrix.conjTranspose_mul,Matrix.mul_assoc _ (run C.phase),
        ← Matrix.mul_assoc (run C.phase),b]
      simp only [Matrix.mul_assoc,← Matrix.mul_assoc Vᴴ V,v,Matrix.one_mul]
    _ = _ := averaged _ _ _

end Realizes

end
end OwfCommit.RowSynthesisClean
