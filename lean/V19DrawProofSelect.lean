import V19DrawProofBits
import V19RankProofRoute
import V19HonestProofBlocks

/-! Uniform register routines for scanning the entire rank tape and
returning the actual permutation table, including the identity fallback.
Only one trial and a success flag are retained by the scan. -/
namespace OwfCommit.V19DrawProofSelect

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofTable (room lift source extended)
open V19CircuitProofPacket (cat)
open V19RoutineProofPredicate (iteWord)
open V19RoutineProofSequence (Data)
open V19HonestProofCases (Bit)
open V19RankProofTable (tableOf)
open PermutationTapeMachine (Trial)
open SimulatorTapeRealization (splitTape)
open V19DrawProofBits (ranks decode)

open private OwfCommit.PermutationTapeMachine.advance_eq from PermutationTapeMachine

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

def record {h : ℕ} (p : Bool × Trial h) : Word := p.1 :: List.ofFn p.2

def saved (n h : ℕ) (v : Bits (ranks n h)) (k : ℕ) : Bool × Trial h :=
  ((List.ofFn (splitTape h n v)).take k).foldl PermutationTapeMachine.advance (false,fun _ => false)

theorem saved_next (n h : ℕ) (v : Bits (ranks n h)) (i : Fin n) :
    saved n h v (i.val+1) =
      PermutationTapeMachine.advance (saved n h v i.val) (splitTape h n v i) := by
  rw [saved,List.take_succ_eq_append_getElem (by simpa only [List.length_ofFn] using i.isLt),
    List.foldl_append,List.foldl_cons,List.foldl_nil,List.getElem_ofFn]
  rfl

theorem saved_finish (n h : ℕ) (v : Bits (ranks n h)) :
    PermutationTapeMachine.finish h (saved n h v n) = decode n h v := by
  rw [saved,List.take_of_length_le (by simp)]
  rfl

variable {X : Type} {r n h : X → ℕ} {u : X → Word}
    {s : ∀ x, Bool × Trial (h x)} {t : ∀ x, Trial (h x)}
    {v : ∀ x, Bits (ranks (n x) (h x))}

theorem update (input : Fits r u) (H : Computes r u (digits h))
    (S : Computes r u (fun x => record (s x))) (T : Computes r u (fun x => List.ofFn (t x))) :
    Computes r u (fun x => record (PermutationTapeMachine.advance (s x) (t x))) := by
  have B : Bit r u (fun x => (s x).1) := V19HonestProofPeek.at_head input S
  have A := V19RankProofReduce.test input T H
  have keep := cat input (literal input [true]) T
  apply (byBit input B S (iteWord input A keep S)).output
  intro x
  rw [OwfCommit.PermutationTapeMachine.advance_eq,V19RankProofDivide.value_vector]
  split_ifs <;> rfl

theorem scan (input : Fits r u) (N : Computes r u (digits n)) (H : Computes r u (digits h))
    (V : Computes r u (fun x => List.ofFn (v x))) :
    Computes r u (fun x => record (saved (n x) (h x) (v x) (n x))) := by
  let f := fun x k => record (saved (n x) (h x) (v x) k)
  have K := V19RankProofWidth.measure input H
  have Z : Computes r u (fun x => f x 0) := by
    apply (cat input (literal input [false]) (uniformBits input K false)).output
    intro x
    simp [f,record,saved,List.ofFn_const]
  have bd : Fits (source n r) (V19RoutineProofFold.state n f) := by
    apply (((size input K).restrict (fun i : Range n => i.1)).add (const _ 1)).mono
    intro i
    simp only [V19RoutineProofFold.state,f,record,List.length_cons,List.length_ofFn,le_refl]
  apply V19RoutineProofFold.fold (f := f) input N Z bd
  intro a U I prev
  let p := fun i : Range n => i.1
  have block := V19HonestProofBlocks.block (m := fun i => n (p i))
    (k := fun i => PermutationTapeMachine.width (h (p i)))
    (z := fun i => v (p i)) (i := fun i => i.2)
    a (U.seq (V.restrict p)) (U.seq (K.restrict p)) I
  have next := update (s := fun i => saved (n (p i)) (h (p i)) (v (p i)) i.2.val)
    (t := fun i => splitTape (h (p i)) (n (p i)) (v (p i)) i.2)
    a (U.seq (H.restrict p)) prev block
  exact next.output (fun i => congrArg record (saved_next _ _ _ i.2).symm)

/-- Uniformly decode the selected rank to the serialized list of images. -/
theorem table (input : Fits r u) (N : Computes r u (digits n)) (H : Computes r u (digits h))
    (V : Computes r u (fun x => List.ofFn (v x))) :
    Data r u (fun _ => ones) (fun x => tableOf (decode (n x) (h x) (v x))) := by
  let p := fun x => saved (n x) (h x) (v x) (n x)
  have S := scan (v := v) input N H V
  have B : Bit r u (fun x => (p x).1) := V19HonestProofPeek.at_head input S
  have T : Computes r u (fun x => List.ofFn (p x).2) := drop input S (number input 1)
  have R := V19RankProofRoute.select (s := fun x => (p x).2) input H B T
  apply R.output
  intro x
  exact congrArg (fun π => V19RoutineProofSequence.serial ones (tableOf π))
    (saved_finish (n x) (h x) (v x))

end OwfCommit.V19DrawProofSelect
