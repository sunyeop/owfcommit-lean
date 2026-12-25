import V19RoutineProofLength
import V19RoutineProofLoop
import V19RoutineProofPair

/-! Take and drop arbitrary prefixes and join two arbitrary words with a length delimiter. -/
namespace OwfCommit.V19RoutineProofSlice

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
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r a : X → ℕ} {u v : X → Word}

theorem discard (r : X → ℕ) (v : X → Word) : Computes r v (fun x => (v x).tail) := by
  refine ⟨_,const r 2,fun s k _ => ⟨tick s,?_⟩⟩
  intro x σ src _
  cases e : v x with
  | nil =>
    rw [e] at src
    dsimp only
    rw [e,List.tail_nil,same_empty src]
    exact branch_empty (f := fun _ => idle ℕ) src (idle_run _)
  | cons b t =>
    rw [e] at src
    dsimp only
    rw [e,List.tail_cons]
    exact branch_pop (f := fun _ => idle ℕ) src (idle_run _)

theorem drop (input : Fits r u) (V : Computes r u v) (N : Computes r u (digits a)) :
    Computes r u (fun x => (v x).drop (a x)) := by
  let st := fun x i => (v x).drop i
  have start : Computes r u (fun x => st x 0) := V.output (by intro x; simp [st])
  apply V19RoutineProofLoop.iterate (state := st) input start N
  let w := fun i : Range a => st i.1 i.2.val
  apply (discard (fun i : Range a => r i.1) w).output
  intro i
  simp [w,st]

theorem take (input : Fits r u) (V : Computes r u v) (N : Computes r u (digits a)) :
    Computes r u (fun x => (v x).take (a x)) := by
  have size := fits_of_computes V input
  have rev := V.seq (V19RoutineProofLength.reverse size)
  have num := minus input (V.seq (V19RoutineProofLength.length size)) N
  have cut := drop input rev num
  apply (cut.seq (V19RoutineProofLength.reverse (fits_of_computes cut input))).output
  intro x
  exact (congrArg List.reverse List.reverse_take.symm).trans (List.reverse_reverse _)

def joinWords (x y : Word) := pack x.length (x ++ y)

@[simp] theorem joinedLen (x y : Word) :
    (joinWords x y).length = x.length + (x.length+y.length+1) := by
  simp [joinWords]

theorem joinBound (p : Fits r u) (q : Fits r v) : Fits r (fun x => joinWords (u x) (v x)) := by
  simp only [Fits,joinedLen]
  exact Poly.add p ((Poly.add p q).add (const r 1))

theorem join {w : X → Word} (input : Fits r u) (V : Computes r u v) (W : Computes r u w) :
    Computes r u (fun x => joinWords (v x) (w x)) := by
  have size := fits_of_computes V input
  exact V19RoutineProofPair.mk input (V.seq (V19RoutineProofLength.length size))
    (V19RoutineProofRelease.append V W input size)

theorem split (input : Fits r (fun x => joinWords (u x) (v x))) :
    let full := fun x => joinWords (u x) (v x)
    Computes r full u ∧ Computes r full v := by
  have h : Fits r (pair (fun x => (u x).length) (fun x => u x ++ v x)) := input
  have size := V19RoutineProofPair.head h
  have rest := V19RoutineProofPair.tail h
  exact ⟨(take h rest size).output (fun _ => List.take_left),
    (drop h rest size).output (fun _ => List.drop_left)⟩

end OwfCommit.V19RoutineProofSlice
