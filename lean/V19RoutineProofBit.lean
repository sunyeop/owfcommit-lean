import V19RoutineProofTable
import V19RoutineProofCompare

/-! Boolean selection, XOR and indexed bit reads on serialized words. -/
namespace OwfCommit.V19RoutineProofBit

open V19UniformWordMachine V19StackProofCode V19StackProofBranches V19StackProofUnary
local infixr:62 " ▷ₛ " => V19StackProofCode.seq
open V19StackProofLower
open V19StackProofRoute
open V19RoutineProofFinite V19RoutineProofGrowth
open V19RoutineProofCalc V19RoutineProofMove V19StackProofCompose
open V19RoutineProofSave V19RoutineProofFlush V19StackProofEmbed
open V19RoutineProofInvoke
open V19RoutineProofJoin
open V19RoutineProofSub V19RoutineProofRelease
open V19RoutineProofPair V19RoutineProofLoop
open V19RoutineProofSlice
open V19RoutineProofTable V19RoutineProofCompare
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n : X → ℕ} {u v w : X → Word} {a b : X → Bool}

theorem toCount (A : Computes r u (fun x => [a x])) :
    Computes r u (digits fun x => (a x).toNat) := by
  apply A.seq
  refine ⟨_,const r 2,?_⟩
  intro s k _
  refine ⟨test s (idle ℕ) (idle ℕ) (put s true),?_⟩
  intro x σ src _
  dsimp only [digits] at src ⊢
  cases e : a x with
  | false =>
    rw [e] at src
    apply branch_pop src
    exact idle_run (wr σ s [])
  | true =>
    rw [e] at src
    apply branch_pop src
    have p := put_run (wr σ s []) s true
    change Runs _ _ (wr (wr σ s []) s (true :: wr σ s [] s)) _ _ at p
    rw [wr_self,wr_twice] at p
    exact p

theorem byBit (input : Fits r u) (A : Computes r u (fun x => [a x]))
    (V : Computes r u v) (W : Computes r u w) :
    Computes r u (fun x => if a x then v x else w x) := by
  apply (selectWord input (toCount A) V W).output
  intro x
  cases a x <;> rfl

theorem xor (input : Fits r u) (A : Computes r u (fun x => [a x]))
    (B : Computes r u (fun x => [b x])) :
    Computes r u (fun x => [(a x).xor (b x)]) := by
  have nb := byBit input B (literal input [false]) (literal input [true])
  apply (byBit input A nb B).output
  intro x
  cases a x <;> cases b x <;> rfl

theorem at_index {m : ℕ} (v : Fin m → Bool) (i : Fin m) :
    ((List.ofFn v).drop i.val).take 1 = [v i] := by
  apply List.ext_getElem
  · simp only [List.length_take,List.length_drop,List.length_ofFn,List.length_cons,List.length_nil]
    omega
  · intro j hj h
    have z : j = 0 := by simpa using h
    subst j
    simp

theorem readBit {v : ∀ x, Fin (n x) → Bool} {i : ∀ x, Fin (n x)} (input : Fits r u)
    (V : Computes r u (fun x => List.ofFn (v x))) (I : Computes r u (digits fun x => (i x).val)) :
    Computes r u (fun x => [v x (i x)]) :=
  (V19RoutineProofSlice.take input (V19RoutineProofSlice.drop input V I)
    (number input 1)).output (fun _ => at_index ..)

theorem xorWords {f g : ∀ x, Fin (n x) → Bool} (input : Fits r u)
    (A : Computes r u (fun x => List.ofFn (f x)))
    (B : Computes r u (fun x => List.ofFn (g x))) :
    Computes r u (fun x => List.ofFn fun i => (f x i).xor (g x i)) := by
  have h := A.seq (V19RoutineProofLength.length (fits_of_computes A input))
  have count : Computes r u (digits n) := h.output
    (fun x => congrArg ones (List.length_ofFn (f := f x)))
  apply V19RoutineProofTable.bits (g := fun x i => (f x i).xor (g x i)) input count
  let p := fun i : Range n => i.1
  have room := V19RoutineProofPair.bounded (within (size input count)) (Poly.restrict input p)
  have J := V19RoutineProofPair.head room
  have rest := V19RoutineProofPair.tail room
  have fst := readBit (v := fun i => f (p i)) (i := fun i => i.2) room (rest.seq (A.restrict p)) J
  have snd := readBit (v := fun i => g (p i)) (i := fun i => i.2) room (rest.seq (B.restrict p)) J
  exact xor room fst snd

theorem uniformBits (input : Fits r u) (count : Computes r u (digits n)) (b : Bool) :
    Computes r u (fun x => List.replicate (n x) b) := by
  have room := V19RoutineProofPair.bounded (within (size input count))
    (Poly.restrict input (fun i : Range n => i.1))
  have made := V19RoutineProofTable.bits (g := fun _ _ => b) input count (literal room [b])
  exact made.output fun _ => List.ofFn_const _ b

end OwfCommit.V19RoutineProofBit
