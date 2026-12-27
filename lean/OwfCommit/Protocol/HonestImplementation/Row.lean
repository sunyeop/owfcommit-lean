import OwfCommit.Protocol.HonestImplementation.Back

/-! A triangular row is accepted exactly when its pivot, prefix, and suffix length are canonical. -/
namespace OwfCommit.HonestImplementationRow

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open FairTapeMachine (WidthCode WidthProgram)
open GateArithmeticTable (room lift index source extended)
open WordAlgorithmSum (logTwo numEq testLt modulo)
open GateArithmeticPacket (cat)
open TwoPhaseCommitment InteractiveHashing HonestOpening
open HonestImplementationBits
open WordAlgorithmVector (eqWord)
open WordAlgorithmPredicate
open IndexedHashCircuitValid (sized of_sized)
open GraphWire (readUnary takeExact parseFrame frame)
open WordAlgorithmEqual (words)
open WordAlgorithmFrame
open WordAlgorithmScan (skip past scan wrap field)
open GraphWire (encodeVector parseVector)
open WordAlgorithmFields
open WordAlgorithmTrace (record body item)
open WordAlgorithmHistory (History sizeOfTrace content make headPart tailPart singleton concat)
open HonestImplementationToeplitz (asBits view)
open WordAlgorithmFold (fold)
open HonestImplementationBack
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

theorem row_unique {n p : ℕ} {w : Message} {h : Bits n} (e : decodeRow n p w = some h) :
    w = encodeRow p h := by
  unfold decodeRow at e
  split at e
  · rename_i pre
    cases tail : w.drop p with
    | nil => simp [tail] at e
    | cons b u =>
      cases b with
      | false => simp [tail] at e
      | true =>
        rw [tail] at e
        have ueq := CopySetup.decodeBits_word e
        calc
          w = w.take p ++ w.drop p := (List.take_append_drop ..).symm
          _ = _ := by rw [pre,tail,ueq]; rfl
  · contradiction

def form (p : ℕ) (v : Message) := List.replicate p false ++ true::v

theorem tail_row {n : ℕ} (p : ℕ) (h : Bits n) : (encodeRow p h).drop (p+1) = List.ofFn h := by
  rw [← List.drop_drop]
  simp [encodeRow]

theorem width_bad {p n : ℕ} {w : Message} (no : (w.drop (p+1)).length ≠ n) :
    decodeRow n p w = none := by
  cases e : decodeRow n p w with
  | none => rfl
  | some h =>
    exfalso
    apply no
    rw [row_unique e,tail_row,List.length_ofFn]

theorem canonical {p n : ℕ} {w : Message} (ok : (w.drop (p+1)).length = n) :
    decodeRow n p w =
      if w = form p (w.drop (p+1)) then some (sized (w.drop (p+1)) ok) else none := by
  split
  · rename_i e
    have a : w = encodeRow p (sized (w.drop (p+1)) ok) := by
      rw [encodeRow,of_sized]
      exact e
    exact (congrArg (decodeRow n p) a).trans (decodeRow_encodeRow ..)
  · rename_i e
    cases d : decodeRow n p w with
    | none => rfl
    | some h =>
      exfalso
      apply e
      rw [row_unique d,tail_row]
      rfl

variable {X : Type} {r p n : X → ℕ} {u w v : X → Word} {c : X → Bool}

theorem construct (input : Fits r u) (P : Computes r u (digits p)) (W : Computes r u w) :
    Computes r u (fun x => form (p x) (w x)) :=
  cat input (uniformBits input P false) (cat input (literal input [true]) W)

theorem valid (input : Fits r u) (P : Computes r u (digits p)) (N : Computes r u (digits n))
    (W : Computes r u w) : Computes r u (fun x => [(decodeRow (n x) (p x) (w x)).isSome]) := by
  have V := drop input W (plus input P (number input 1))
  have eq := words input W (construct input P V)
  apply (both input (natEq input (len input V) N) eq).output
  intro x
  by_cases h : ((w x).drop (p x+1)).length = n x
  · rw [canonical h]
    rw [decide_eq_true h,Bool.true_and]
    split
    · rename_i ok
      rw [decide_eq_true ok]
      rfl
    · rename_i no
      rw [decide_eq_false no]
      rfl
  · rw [decide_eq_false h,Bool.false_and,width_bad h]
    rfl

theorem innerStep (input : Fits r u) (P : Computes r u (digits p)) (C : Computes r u (fun x => [c x]))
    (W : Computes r u w) (V : Computes r u v)
    (ok : ∀ x, ((w x).drop (p x+1)).length = (v x).length) :
    Computes r u (fun x => grow (p x) (c x) (w x) (v x)) := by
  have S := drop input W (plus input P (number input 1))
  have eq := words input W (construct input P S)
  have A : Computes r u (fun x => List.ofFn (sized ((w x).drop (p x+1)) (ok x))) :=
    S.output (fun _ => (of_sized ..).symm)
  have value := WordAlgorithmBit.xor input C (dot input A (asBits V))
  apply (iteWord input eq (cat input (literal input [true]) (cat input value V)) (literal input [])).output
  intro x
  rw [grow,growAt,canonical (ok x)]
  split <;> simp [view]

theorem growStep (input : Fits r u) (P : Computes r u (digits p)) (C : Computes r u (fun x => [c x]))
    (W : Computes r u w) (V : Computes r u v) :
    Computes r u (fun x => grow (p x) (c x) (w x) (v x)) := by
  let good (x : X) := ((w x).drop (p x+1)).length = (v x).length
  apply branch input (natEq input (len input (drop input W (plus input P (number input 1)))) (len input V))
  · let a := Subtype.val (p := good)
    exact innerStep (Poly.restrict input a) (P.restrict a) (C.restrict a)
      (W.restrict a) (V.restrict a) (fun i => i.property)
  · let a := Subtype.val (p := fun x => ¬ good x)
    apply (literal (Poly.restrict input a) []).output
    intro i
    have bad : ((w i.val).drop (p i.val+1)).length ≠ (v i.val).length := i.property
    change [] = grow (p i.val) (c i.val) (w i.val) (v i.val)
    rw [grow,growAt,width_bad bad]

end OwfCommit.HonestImplementationRow
