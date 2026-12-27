import OwfCommit.Hashing.TargetReduction.Encoding
import OwfCommit.Hashing.TargetReduction.Chain
import OwfCommit.Hashing.TargetReduction.Parallel

/-! One fixed formula for every public length. The hash evaluates all width and threshold choices, with independent keys at every position. The simultaneous security proof uses one good choice without passing it to any program. -/
namespace OwfCommit.TargetReductionPacket

open TargetReductionMean TargetReductionLinear TargetReductionConcentration TargetReductionThreshold TargetReductionBucket TargetReductionBound TargetReductionEncoding TargetReductionAdapt TargetReductionChain TargetReductionParallel
open NativeTargetHash (pack)
open TwoPhaseCommitment (splitTape)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {v n : ℕ}

def number (v n : ℕ) := copies v (n+1)
def block (v n : ℕ) := number v n * v
def guesses (v n : ℕ) := (v+1) * block v n
def output (v n : ℕ) := guesses v n * block v n
def depth (v n : ℕ) := output v n + 1
def input (v n : ℕ) := block v n + depth v n
def keyWidth (v n : ℕ) := guesses v n * (depth v n * capacity v (number v n))
def cases (v n : ℕ) := guesses v n * (depth v n * (number v n * v))

abbrev Choice (v n : ℕ) := Fin (guesses v n) × (Fin (depth v n) × (Fin (number v n) × Fin v))
abbrev Public (v n : ℕ) := Fin (guesses v n) → Fin (depth v n) → Bits (capacity v (number v n))

def selector (v n : ℕ) : Choice v n ≃ Fin (cases v n) :=
  (Equiv.prodCongr (Equiv.refl _) ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans
    finProdFinEquiv)).trans finProdFinEquiv

def publicKey (v n : ℕ) : Bits (keyWidth v n) ≃ Public v n :=
  rows (guesses v n) pack.symm

theorem compress (v n : ℕ) : output v n < input v n := by unfold input depth; omega

def withUnit {X : Type} : X ≃ X × Unit where
  toFun x := (x,())
  invFun := Prod.fst
  left_inv _ := rfl
  right_inv _ := rfl

def position (v n : ℕ) : Fin (guesses v n) ≃ Fin (v+1) × Fin (block v n) := finProdFinEquiv.symm

variable (g : Bits v → Bits v)

def column (n : ℕ) (j : Fin (guesses v n)) :=
  full g (number v n) (position v n j).1 (position v n j).2

def family (n : ℕ) :
    Trial v (Bits (keyWidth v n)) (Bits (input v n)) (Bits (output v n)) (Choice v n) :=
  widen (parallel fun j => chain (column g n j) (depth v n))
    ((publicKey v n).trans withUnit)
    ((splitTape (block v n) (depth v n)).trans withUnit)
    (withUnit.symm.trans pack)

def cost (v n : ℕ) : ℝ := depth v n * (6 * rate (n+1))

theorem evaluate (k : Bits (keyWidth v n)) (x : Bits (input v n)) :
    (family g n).eval k x =
      pack (fun j => path (column g n j) (publicKey v n k j)
        (splitTape (block v n) (depth v n) x) (depth v n)) := rfl

end
end OwfCommit.TargetReductionPacket
