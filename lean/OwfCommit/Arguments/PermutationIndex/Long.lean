import OwfCommit.Arguments.PermutationIndex.Divide

/-! Compile exact binary long division by a variable positive unary divisor. -/
namespace OwfCommit.PermutationIndexLong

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
open WordAlgorithmScan (skip past scan wrap field)
open GraphWire (encodeVector parseVector)
open WordAlgorithmFields
open WordAlgorithmTrace (record body item)
open WordAlgorithmHistory (History sizeOfTrace content make headPart tailPart singleton concat)
open WordAlgorithmArray (front)
open WordAlgorithmGather (same every histories)
open HonestImplementationPrefix (entryAt)
open HonestImplementationExecute (Engine provided adapt)
open WordAlgorithmSequence (Data serial total serial_size total_ofFn)
open HonestImplementationJob (unpack)
open PermutationDecoder (binary unrank)
open PermutationTapeMachine (Trial)
open HamiltonianProtocol (Relabeling)
open PermutationIndexDivide (accumulate value value_empty value_snoc value_append value_vector
  divide quotient invariant snoc)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def pairWord (s : ℕ × Word) := pack s.1 s.2

variable {X : Type} {r d : X → ℕ} {u w : X → Word} {b : X → Bool} {s : X → ℕ × Word}

theorem step (input : Fits r u) (D : Computes r u (digits d))
    (U : Computes r u (fun x => pairWord (s x))) (B : Computes r u (fun x => [b x])) :
    Computes r u (fun x => pairWord (PermutationIndexDivide.step (d x) (s x) (b x))) := by
  obtain ⟨R,Q⟩ := HonestImplementationJob.unpack (n := fun x => (s x).1)
    (v := fun x => (s x).2) input U
  have A := plus input (times input (number input 2) R) (toCount B)
  have L := WordAlgorithmPair.mk input A (cat input Q (literal input [false]))
  have Y := WordAlgorithmPair.mk input (minus input A D) (cat input Q (literal input [true]))
  apply (iteWord input (natLt input A D) L Y).output
  intro x
  by_cases h : 2*(s x).1 + (b x).toNat < d x <;>
    simp only [PermutationIndexDivide.step,h,ite_true,ite_false] <;> rfl

theorem encode (input : Fits r u) (W : Computes r u w)
    (D : Computes r u (digits d)) (pos : ∀ x, 0 < d x) :
    Computes r u (fun x => pairWord (divide (d x) (w x))) := by
  let m := fun x => (w x).length
  let p := fun i : Range m => i.1
  let f := fun x j => pairWord (divide (d x) ((w x).take j))
  have limit := ((size input D).add (fits_of_computes W input)).add (const r 1)
  have bd : Fits (source m r) (WordAlgorithmFold.state m f) := by
    apply (limit.restrict p).mono
    intro i
    have h := invariant (pos (p i)) ((w (p i)).take i.2.val)
    change (pairWord (divide (d (p i)) ((w (p i)).take i.2.val))).length ≤
      d (p i) + (w (p i)).length + 1
    rw [pairWord,pack_len,h.2.1,List.length_take]
    omega
  have go : Computes r u (fun x => f x (m x)) := by
    apply WordAlgorithmFold.fold (f := f) input (len input W) (literal input [false]) bd
    intro h A J U
    have B := HonestImplementationBits.unpack (j := fun i => i.2) h (A.seq (W.restrict p)) J
    have T := step (s := fun i => divide (d (p i)) ((w (p i)).take i.2.val))
      h (A.seq (D.restrict p)) U B
    apply T.output
    intro i
    dsimp only [f,p]
    rw [List.take_succ_eq_append_getElem i.2.isLt,snoc]
    rfl
  exact go.output (fun _ => by simp [f,m])

theorem compiled (input : Fits r u) (W : Computes r u w)
    (D : Computes r u (digits d)) (pos : ∀ x, 0 < d x) :
    Computes r u (digits fun x => (divide (d x) (w x)).1) ∧
      Computes r u (fun x => (divide (d x) (w x)).2) :=
  HonestImplementationJob.unpack (n := fun x => (divide (d x) (w x)).1)
    (v := fun x => (divide (d x) (w x)).2) input (encode input W D pos)

end OwfCommit.PermutationIndexLong
