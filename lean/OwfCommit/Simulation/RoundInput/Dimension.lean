import OwfCommit.Simulation.RoundInput.Binary
import OwfCommit.Arguments.Verifiers.ScopeGenerator

/-! The width and power-of-two test use only the encoded digits, never one unary cell per state. -/
namespace OwfCommit.RoundInputCodeDimension

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmFlush WordAlgorithmGrowth WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticTable (room lift source extended)
open GateArithmeticPacket (cat)
open UniformWordMachine (Machine Result)
open HonestImplementationBits (len width)
open PermutationIndexDivide (value value_append value_empty value_snoc)
open WordAlgorithmPredicate (Checks branch natEq natLt iteWord transfer)
open WordAlgorithmSum (numEq)
open NPRowCodec (encodeNat)
open GuessCircuitCost (Round)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.ScopeGenerator.dimensionWidth OwfCommit.ScopeGenerator.digits
  from OwfCommit.Arguments.Verifiers.ScopeGenerator

theorem bit_width (d : ℕ) :
    (RoundInputCodeBinary.repr d).length - 1 + (if ((RoundInputCodeBinary.repr d).drop 1).contains true then 1 else 0) = Nat.clog 2 d :=
  OwfCommit.ScopeGenerator.dimensionWidth d

theorem exact_power (d : ℕ) : (RoundInputCodeBinary.repr d).length = Nat.clog 2 d + 1 ↔ 2^Nat.clog 2 d = d := by
  rw [RoundInputCodeBinary.length]
  constructor
  · intro eq
    have h : Nat.clog 2 d < Nat.clog 2 (d+1) := by omega
    have lower := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mp h
    have upper := Nat.le_pow_clog Nat.one_lt_two d
    omega
  · intro eq
    have lt := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr
      (show 2^Nat.clog 2 d < d+1 by omega)
    have p : 0 < 2^Nat.clog 2 d := by positivity
    have ge : Nat.clog 2 (d+1) ≤ Nat.clog 2 d+1 :=
      (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (by rw [pow_succ]; omega)
    omega

theorem all_zero (w : Word) : (w.contains true = true) ↔ w ≠ List.replicate w.length false := by
  induction w with
  | nil => simp
  | cons b w ih =>
    simp only [List.contains_iff_mem] at ih
    cases b <;> simp [List.replicate_succ,ih]

variable {X : Type} {r d : X → ℕ} {u : X → Word}

theorem precision (input : Fits r u) (D : Computes r u (fun x => RoundInputCodeBinary.repr (d x))) :
    Computes r u (digits fun x => Nat.clog 2 (d x)) := by
  have K := minus input (len input D) (number input 1)
  have W := drop input D (number input 1)
  have Z := WordAlgorithmEqual.words input W (uniformBits input (len input W) false)
  have L : Computes r u (digits fun x =>
      if ((RoundInputCodeBinary.repr (d x)).drop 1).contains true then 1 else 0) := by
    apply (iteWord input Z (number input 0) (number input 1)).output
    intro x
    simp only [digits,all_zero,ne_eq,ite_not]
    split <;> rfl
  exact numEq (plus input K L) (fun _ => bit_width _)

theorem supported (input : Fits r u) (D : Computes r u (fun x => RoundInputCodeBinary.repr (d x))) :
    Checks r u (fun x => 2^Nat.clog 2 (d x) = d x) :=
  transfer (natEq input (len input D) (plus input (precision input D) (number input 1)))
    (fun _ => exact_power _)

end OwfCommit.RoundInputCodeDimension
