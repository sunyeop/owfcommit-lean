import V19PaddedFairTape
import V19AverageProofMass

/-! The number of logical selectors is polynomially bounded. A
computable physical tape has room for the selector and a terminal one,
and its own number of outcomes is polynomially bounded. -/
namespace OwfCommit.V19TapeProofWidth

open V19FairTapeMachine V19PooledInverterSynthesis V19PaddedFairTape
open private OwfCommit.V19HonestTapeCost.Poly.add OwfCommit.V19HonestTapeCost.Poly.mul
  OwfCommit.V19HonestTapeCost.Poly.constant OwfCommit.V19HonestTapeCost.Poly.mono
  OwfCommit.V19HonestTapeCost.Poly.pow from V19HonestTapeCost
open private OwfCommit.V19SelectorWidthCode.Bounded OwfCommit.V19SelectorWidthCode.add
  OwfCommit.V19SelectorWidthCode.literal OwfCommit.V19SelectorWidthCode.logarithm
  from V19SelectorWidthCode
open private OwfCommit.PermutationSampling.padded_le_twice from PermutationSampling
open V19InverterValidExecution
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

abbrev Small (w : ℕ → ℕ) := Polynomial (fun n => 2^w n)

theorem selector_small {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : V19PublicKey.Index F)
    (f : FunctionFamily d) (hash : Polynomial F.input) : Small (width I f) := by
  let add := @OwfCommit.V19HonestTapeCost.Poly.add
  let mul := @OwfCommit.V19HonestTapeCost.Poly.mul
  let pow := @OwfCommit.V19HonestTapeCost.Poly.pow
  let mono := @OwfCommit.V19HonestTapeCost.Poly.mono
  let constant := OwfCommit.V19HonestTapeCost.Poly.constant
  have base : Polynomial (fun n => n+1) := ⟨1,1,by simp⟩
  have root := V19SelectorWidthCode.padded_polynomial hash
  have copies : Polynomial (fun n => (V19Grid.schedule I.wire f).copies.count n) :=
    mono (mul (mul (constant 8) (pow base 6)) (add root (constant 1))) (V19Grid.copiesBound I.wire f)
  apply mono (mul (constant 4) copies)
  intro n
  have le := V19AverageProofMass.tape_card_le I f n
  rw [← Fintype.card_congr (validEquiv I f n)] at le
  simp only [Tape,Copy,Bits,V19PooledInverterInstrument.Component,V19PooledInverterInstrument.Repetition,
    Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at le
  exact le

variable {w : ℕ → ℕ} (C : Cover (fun n => 2^w n))

def length (n : ℕ) := Nat.clog 2 (C.size n + 1)

def program : WidthProgram :=
  .log2 (.add (controller C.c C.k).program (.literal 1))

theorem bounded : OwfCommit.V19SelectorWidthCode.Bounded (program C) := by
  have h : OwfCommit.V19SelectorWidthCode.Bounded (controller C.c C.k).program := by
    refine ⟨?_,(controller C.c C.k).polynomial⟩
    simpa only [WidthCode.result] using cap_poly C.c C.k
  exact OwfCommit.V19SelectorWidthCode.logarithm
    (OwfCommit.V19SelectorWidthCode.add h (OwfCommit.V19SelectorWidthCode.literal 1))

def physical : WidthCode (length C) where
  program := program C
  result n := by
    simp only [program,WidthProgram.execute,WidthCode.result,WidthProgram.log_result,length,Cover.size]
  polynomial := (bounded C).2

theorem length_poly : Polynomial (length C) := by
  have h : Polynomial (fun n => ((physical C).program.execute n).1) := (bounded C).1
  simpa only [WidthCode.result] using h

theorem room (n : ℕ) : w n < length C n := by
  have h : 2^(w n) < 2^(length C n) := (Nat.lt_succ_of_le (C.fits n)).trans_le
    (Nat.le_pow_clog Nat.one_lt_two _)
  exact Nat.lt_of_not_ge fun h' => h.not_ge (Nat.pow_le_pow_right (by decide) h')

theorem small : Small (length C) := by
  refine OwfCommit.V19HonestTapeCost.Poly.mono
    (OwfCommit.V19HonestTapeCost.Poly.mul (OwfCommit.V19HonestTapeCost.Poly.constant 2)
      (OwfCommit.V19HonestTapeCost.Poly.add (cap_poly C.c C.k)
        (OwfCommit.V19HonestTapeCost.Poly.constant 1))) ?_
  exact fun n => OwfCommit.PermutationSampling.padded_le_twice (Nat.succ_pos _)

end OwfCommit.V19TapeProofWidth
