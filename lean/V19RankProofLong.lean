import V19RankProofDivide

/-! Compile exact binary long division by a variable positive unary divisor. -/
namespace OwfCommit.V19RankProofLong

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

def pairWord (s : ℕ × Word) := pack s.1 s.2

variable {X : Type} {r d : X → ℕ} {u w : X → Word} {b : X → Bool} {s : X → ℕ × Word}

theorem step (input : Fits r u) (D : Computes r u (digits d))
    (U : Computes r u (fun x => pairWord (s x))) (B : Computes r u (fun x => [b x])) :
    Computes r u (fun x => pairWord (V19RankProofDivide.step (d x) (s x) (b x))) := by
  obtain ⟨R,Q⟩ := V19HonestProofJob.unpack (n := fun x => (s x).1)
    (v := fun x => (s x).2) input U
  have A := plus input (times input (number input 2) R) (toCount B)
  have L := V19RoutineProofPair.mk input A (cat input Q (literal input [false]))
  have Y := V19RoutineProofPair.mk input (minus input A D) (cat input Q (literal input [true]))
  apply (iteWord input (natLt input A D) L Y).output
  intro x
  by_cases h : 2*(s x).1 + (b x).toNat < d x <;>
    simp only [V19RankProofDivide.step,h,ite_true,ite_false] <;> rfl

theorem encode (input : Fits r u) (W : Computes r u w)
    (D : Computes r u (digits d)) (pos : ∀ x, 0 < d x) :
    Computes r u (fun x => pairWord (divide (d x) (w x))) := by
  let m := fun x => (w x).length
  let p := fun i : Range m => i.1
  let f := fun x j => pairWord (divide (d x) ((w x).take j))
  have limit := ((size input D).add (fits_of_computes W input)).add (const r 1)
  have bd : Fits (source m r) (V19RoutineProofFold.state m f) := by
    apply (limit.restrict p).mono
    intro i
    have h := invariant (pos (p i)) ((w (p i)).take i.2.val)
    change (pairWord (divide (d (p i)) ((w (p i)).take i.2.val))).length ≤
      d (p i) + (w (p i)).length + 1
    rw [pairWord,pack_len,h.2.1,List.length_take]
    omega
  have go : Computes r u (fun x => f x (m x)) := by
    apply V19RoutineProofFold.fold (f := f) input (len input W) (literal input [false]) bd
    intro h A J U
    have B := V19HonestProofBits.unpack (j := fun i => i.2) h (A.seq (W.restrict p)) J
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
  V19HonestProofJob.unpack (n := fun x => (divide (d x) (w x)).1)
    (v := fun x => (divide (d x) (w x)).2) input (encode input W D pos)

end OwfCommit.V19RankProofLong
