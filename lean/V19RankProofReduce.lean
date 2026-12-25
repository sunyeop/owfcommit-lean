import V19RankProofLong

/-! Compare any binary rank with a factorial using only divisions by the successive small integers. -/
namespace OwfCommit.V19RankProofReduce

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19FairTapeMachine (WidthCode WidthProgram)
open V19CircuitProofTable (room lift index source extended)
open V19RoutineProofSum (logTwo numEq testLt modulo)
open V19CircuitProofPacket (cat)
open TwoPhaseCommitment InteractiveHashing HonestOpening
open V19HonestProofBits
open V19RoutineProofVector (eqWord)
open V19RoutineProofPredicate
open V19HashProofValid (sized of_sized)
open GraphWire (readUnary takeExact parseFrame frame)
open V19RoutineProofEqual (words)
open V19RoutineProofScan (skip past scan wrap field)
open GraphWire (encodeVector parseVector)
open V19RoutineProofFields
open V19RoutineProofTrace (record body item)
open V19RoutineProofHistory (History sizeOfTrace content make headPart tailPart singleton concat)
open V19RoutineProofArray (front)
open V19RoutineProofGather (same every histories)
open V19HonestProofPrefix (entryAt)
open V19HonestProofExecute (Engine provided adapt)
open V19RoutineProofSequence (Data serial total serial_size total_ofFn)
open V19HonestProofJob (unpack)
open PermutationDecoder (binary unrank)
open PermutationTapeMachine (Trial)
open HamiltonianProtocol (Relabeling)
open V19RankProofDivide (accumulate value value_empty value_snoc value_append value_vector
  divide quotient invariant snoc)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def shrink (w : Word) : ℕ → Word
  | 0 => w
  | h+1 => (divide (h+1) (shrink w h)).2

theorem length (w : Word) (h : ℕ) : (shrink w h).length = w.length := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [shrink,(invariant (Nat.succ_pos h) _).2.1,ih]

theorem correct (w : Word) (h : ℕ) : value (shrink w h) = value w / h.factorial := by
  induction h with
  | zero => simp [shrink]
  | succ h ih =>
    rw [shrink,(quotient (Nat.succ_pos h) _).1,ih,Nat.div_div_eq_div_mul,
      Nat.mul_comm h.factorial,← Nat.factorial_succ]

theorem zero_iff (w : Word) : value w = 0 ↔ w = List.replicate w.length false := by
  induction w using List.reverseRecOn with
  | nil => simp [value_empty]
  | append_singleton w b ih =>
    rw [value_snoc,List.length_append,List.length_singleton,List.replicate_add]
    cases b <;> simp [ih]

theorem fits_iff (w : Word) (h : ℕ) :
    shrink w h = List.replicate w.length false ↔ value w < h.factorial := by
  rw [← length w h,← zero_iff,correct,Nat.div_eq_zero_iff_lt (Nat.factorial_pos _)]

variable {X : Type} {r n : X → ℕ} {u w : X → Word}

theorem reduce (input : Fits r u) (W : Computes r u w) (N : Computes r u (digits n)) :
    Computes r u (fun x => shrink (w x) (n x)) := by
  let f := fun x j => shrink (w x) j
  have bd : Fits (source n r) (V19RoutineProofFold.state n f) := by
    apply ((fits_of_computes W input).restrict (fun i : Range n => i.1)).mono
    exact fun _ => (length ..).le
  apply V19RoutineProofFold.fold (f := f) input N W bd
  intro h _ J T
  exact (V19RankProofLong.compiled h T (plus h J (number h 1)) (fun _ => Nat.succ_pos _)).2

theorem test (input : Fits r u) (W : Computes r u w) (N : Computes r u (digits n)) :
    Checks r u (fun x => value (w x) < (n x).factorial) :=
  transfer (words input (reduce input W N) (uniformBits input (len input W) false))
    (fun _ => fits_iff ..)

end OwfCommit.V19RankProofReduce
