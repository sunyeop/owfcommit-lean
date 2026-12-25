import V19RoundProofBinary
import V19ScopeGenerator

/-! The width and power-of-two test use only the encoded digits, never one unary cell per state. -/
namespace OwfCommit.V19RoundProofDimension

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofFlush V19RoutineProofGrowth V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofTable (room lift source extended)
open V19CircuitProofPacket (cat)
open V19UniformWordMachine (Machine Result)
open V19HonestProofBits (len width)
open V19RankProofDivide (value value_append value_empty value_snoc)
open V19RoutineProofPredicate (Checks branch natEq natLt iteWord transfer)
open V19RoutineProofSum (numEq)
open V19NPRowCodec (encodeNat)
open GuessCircuitCost (Round)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.V19ScopeGenerator.dimensionWidth OwfCommit.V19ScopeGenerator.digits
  from V19ScopeGenerator

theorem bit_width (d : ℕ) :
    (V19RoundProofBinary.repr d).length - 1 + (if ((V19RoundProofBinary.repr d).drop 1).contains true then 1 else 0) = Nat.clog 2 d :=
  OwfCommit.V19ScopeGenerator.dimensionWidth d

theorem exact_power (d : ℕ) : (V19RoundProofBinary.repr d).length = Nat.clog 2 d + 1 ↔ 2^Nat.clog 2 d = d := by
  rw [V19RoundProofBinary.length]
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

theorem precision (input : Fits r u) (D : Computes r u (fun x => V19RoundProofBinary.repr (d x))) :
    Computes r u (digits fun x => Nat.clog 2 (d x)) := by
  have K := minus input (len input D) (number input 1)
  have W := drop input D (number input 1)
  have Z := V19RoutineProofEqual.words input W (uniformBits input (len input W) false)
  have L : Computes r u (digits fun x =>
      if ((V19RoundProofBinary.repr (d x)).drop 1).contains true then 1 else 0) := by
    apply (iteWord input Z (number input 0) (number input 1)).output
    intro x
    simp only [digits,all_zero,ne_eq,ite_not]
    split <;> rfl
  exact numEq (plus input K L) (fun _ => bit_width _)

theorem supported (input : Fits r u) (D : Computes r u (fun x => V19RoundProofBinary.repr (d x))) :
    Checks r u (fun x => 2^Nat.clog 2 (d x) = d x) :=
  transfer (natEq input (len input D) (plus input (precision input D) (number input 1)))
    (fun _ => exact_power _)

end OwfCommit.V19RoundProofDimension
