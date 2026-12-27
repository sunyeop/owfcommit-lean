import OwfCommit.Binding.PaddedFairTape
import OwfCommit.Extraction.SelectorMass.Mass

/-! The number of logical selectors is polynomially bounded. A
computable physical tape has room for the selector and a terminal one,
and its own number of outcomes is polynomially bounded. -/
namespace OwfCommit.TapeSimulationWidth

open FairTapeMachine PooledInverterSynthesis PaddedFairTape
open private OwfCommit.HonestTapeCost.Poly.add OwfCommit.HonestTapeCost.Poly.mul
  OwfCommit.HonestTapeCost.Poly.constant OwfCommit.HonestTapeCost.Poly.mono
  OwfCommit.HonestTapeCost.Poly.pow from OwfCommit.Trees.HonestTapeCost
open private OwfCommit.SelectorWidthCode.Bounded OwfCommit.SelectorWidthCode.add
  OwfCommit.SelectorWidthCode.literal OwfCommit.SelectorWidthCode.logarithm
  from OwfCommit.Circuits.Gates.SelectorWidthCode
open private OwfCommit.PermutationSampling.padded_le_twice from OwfCommit.Arguments.Permutations.PermutationSampling
open InverterValidExecution
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

abbrev Small (w : ℕ → ℕ) := Polynomial (fun n => 2^w n)

theorem selector_small {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : PublicHashKey.Index F)
    (f : FunctionFamily d) (hash : Polynomial F.input) : Small (width I f) := by
  let add := @OwfCommit.HonestTapeCost.Poly.add
  let mul := @OwfCommit.HonestTapeCost.Poly.mul
  let pow := @OwfCommit.HonestTapeCost.Poly.pow
  let mono := @OwfCommit.HonestTapeCost.Poly.mono
  let constant := OwfCommit.HonestTapeCost.Poly.constant
  have base : Polynomial (fun n => n+1) := ⟨1,1,by simp⟩
  have root := SelectorWidthCode.padded_polynomial hash
  have copies : Polynomial (fun n => (ProtocolGrid.schedule I.wire f).copies.count n) :=
    mono (mul (mul (constant 8) (pow base 6)) (add root (constant 1))) (ProtocolGrid.copiesBound I.wire f)
  apply mono (mul (constant 4) copies)
  intro n
  have le := SelectorMass.tape_card_le I f n
  rw [← Fintype.card_congr (validEquiv I f n)] at le
  simp only [Tape,Copy,Bits,PooledInverterInstrument.Component,PooledInverterInstrument.Repetition,
    Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at le
  exact le

variable {w : ℕ → ℕ} (C : Cover (fun n => 2^w n))

def length (n : ℕ) := Nat.clog 2 (C.size n + 1)

def program : WidthProgram :=
  .log2 (.add (controller C.c C.k).program (.literal 1))

theorem bounded : OwfCommit.SelectorWidthCode.Bounded (program C) := by
  have h : OwfCommit.SelectorWidthCode.Bounded (controller C.c C.k).program := by
    refine ⟨?_,(controller C.c C.k).polynomial⟩
    simpa only [WidthCode.result] using cap_poly C.c C.k
  exact OwfCommit.SelectorWidthCode.logarithm
    (OwfCommit.SelectorWidthCode.add h (OwfCommit.SelectorWidthCode.literal 1))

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
  refine OwfCommit.HonestTapeCost.Poly.mono
    (OwfCommit.HonestTapeCost.Poly.mul (OwfCommit.HonestTapeCost.Poly.constant 2)
      (OwfCommit.HonestTapeCost.Poly.add (cap_poly C.c C.k)
        (OwfCommit.HonestTapeCost.Poly.constant 1))) ?_
  exact fun n => OwfCommit.PermutationSampling.padded_le_twice (Nat.succ_pos _)

end OwfCommit.TapeSimulationWidth
