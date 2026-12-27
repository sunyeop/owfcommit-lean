import OwfCommit.Circuits.RowSynthesis.Clean
import OwfCommit.Circuits.RowSynthesis.Read

/-! Exact clean columns of the addressed probe lists. The response
preparation and the filter are computed on a single initialized data
register. The Record computation may already have used that register. -/
namespace OwfCommit.RowSynthesisProgram

open Matrix SimulatorCost ClassicalInteraction VerifierInputWalk HeavyParentInstrument
open RowSynthesisBank RowSynthesisPorts RowSynthesisClean RowSynthesisBlock
open RowSynthesisProjection RowSynthesisCoin RowSynthesisRewind RowSynthesisBudget
open RowSynthesisMark RowSynthesisFourier RowSynthesisRecord RowSynthesisSlice
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false

variable {w d p : ℕ} {Q : Type} (P : Bits w → Program (Option (Bool × Q)) d)
    (c : Coin) (r : ℕ)
local notation "D" => CHVFullSpaceNode.dim P
local notation "L" => Label w c
local notation "Y" => Bits (w+1)
local notation "N" => probes c r
local notation "M" => grid c r

abbrev Register (p : ℕ) := Matrix (Space p) (Fin D) ℂ

section
variable {A H K : Type} [Fintype A] [Fintype H] [Fintype K]
  {seed op : Steps p} {X : Matrix (Space p) H ℂ}

omit [Fintype H] in
private theorem seed_single {Z : Matrix (Space p) A ℂ}
    {T : Matrix A H ℂ} {U : Matrix A A ℂ}
    (prepared : Moves seed X Z T) (crop : Zᴴ * run op * Z = U) :
    Zᴴ * run (seed ++ op) * X = U*T := by
  unfold Moves at prepared
  rw [run_append,Matrix.mul_assoc,Matrix.mul_assoc,prepared,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,crop]

omit [Fintype H] in
private theorem seed_many {E : K → Matrix (Space p) A ℂ}
    {T : K → Matrix A H ℂ} {Z : Matrix A A ℂ}
    (prepared : Moves seed X (ports E) (bank T)) (y : K)
    (crop : (E y)ᴴ * run op * E y = Z)
    (off : ∀ z : K, z ≠ y → (E y)ᴴ * run op * E z = 0) :
    (E y)ᴴ * run (seed ++ op) * X = Z * T y := by
  unfold Moves at prepared
  rw [run_append,Matrix.mul_assoc,Matrix.mul_assoc,prepared,
    concatenate,Matrix.mul_sum,Matrix.mul_sum, Finset.sum_eq_single_of_mem y (Finset.mem_univ _)]
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,crop]
  · intro z _ h
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,off z h,Matrix.zero_mul]

end

structure Body (p n : ℕ) where
  seed : Steps p
  filter : Code p n

def Body.word {n : ℕ} (body : Body p n) := body.seed ++ body.filter.word

structure Responds (body : Body p N) (y : Y) (input : Register P p)
    (output : L → Register P p) where
  seed : Moves body.seed input (ports output) (prepare P c)
  filter : Realizes body.filter (ports output) (Matrix.blockDiagonal (pair P c y).oracle)
    (RowSynthesisBank.fair _ Bool) (@RowSynthesisMark.vote N)

variable {P c r}

theorem Responds.block {body : Body p N} {y : Y} {E : Register P p} {O : L → Register P p}
    (R : Responds (p := p) P c r body y E O) :
    (ports O)ᴴ * run body.word * E = clean (pair P c y) N := by
  have a := R.filter.compression
  rw [vote_mean] at a
  exact seed_single (op := body.filter.word) R.seed a

theorem Responds.slice {body : Body p N} {y : Y} {E : Register P p} {O : L → Register P p}
    (R : Responds (p := p) P c r body y E O) (l : L) :
    (O l)ᴴ * run body.word * E = RowSynthesisSlice.slice (clean (pair P c y) N) l := by
  rw [← R.block]
  rfl

variable (P c r)

structure Captures (body : Body p N) (input : Register P p)
    (output : Y → Register P p) where
  seed : Moves body.seed input (ports output) (bank (fourier P))
  filter (y : Y) : Realizes body.filter (output y) (oracle P y)
    (RowSynthesisBank.fair (Fin D) (Bits w)) (@testSign N c M)
  separate (y z : Y) (h : z ≠ y) :
    (output y)ᴴ * run body.filter.word * output z = 0

variable {P c r}

theorem Captures.block {F : Bits (w+1) → Register P p} {body : Body p N} {E : Register P p}
    (R : Captures (p := p) P c r body E F) (hr : 0 < r) (y : Y) :
    (F y)ᴴ * run body.word * E = column P c.η N M y := by
  have a := (R.filter y).compression
  rw [test_mean c (probes_pos c hr)] at a
  exact seed_many (op := body.filter.word) R.seed y a (R.separate y)

/-- A static register check at the interface. The response leaves the
record label and its probe scratch untouched. The record stage does
not consume any of the response scratch. -/
structure Separate (u v : Steps p) (E F : Register P p)
    (O : L → Register P p) where
  fresh : Matrix (Space p) (Space p) ℂ
  done : Matrix (Space p) (Space p) ℂ
  first : fresh * (run u * E) = run u * E
  preserves : done * run v = run v * done
  second (l : L) : (O l)ᴴ * done = (O l)ᴴ
  intersection : done * fresh = F * Fᴴ

theorem combine {F : Bits (w+1) → Register P p} {body T : Body p N} {E : Register P p} {y : Y} {O : L → Register P p}
     (A : Captures (p := p) P c r body E F)
    (R : Responds (p := p) P c r T y (F y) O)
    (J : Separate (p := p) (P := P) (c := c) body.word T.word E (F y) O) (hr : 0 < r) (l : L) :
    (O l)ᴴ * run (body.word ++ T.word) * E =
      slice (clean (pair P c y) N) l * column P c.η N M y := by
  rw [run_append,← R.slice l,← A.block hr y]
  calc
    _ = (O l)ᴴ * J.done * run T.word * (J.fresh * (run body.word * E)) := by
      rw [J.second,J.first]
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [Matrix.mul_assoc (O l)ᴴ,J.preserves,Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.mul_assoc J.done,J.intersection]
      simp only [Matrix.mul_assoc]

end
end OwfCommit.RowSynthesisProgram
