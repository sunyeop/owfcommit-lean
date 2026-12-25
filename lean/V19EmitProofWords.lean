import V19EmitProofFeed
import V19EmitProofProgram

/-! Uniform emission of finite gate lists, including renamed sender
calls and chronological repetitions parameterized by the current index. -/
namespace OwfCommit.V19EmitProofWords

open SimulatorCost V19FiniteGateSet V19DecodeProofWalk
open V19StackProofCode (Word)
open V19StackProofUnary (ones)
open V19RoutineProofCalc V19RoutineProofJoin V19RoutineProofLoop V19RoutineProofSub
open V19CircuitProofTable (room lift index source extended)
open V19RoutineProofTable (Given)
open V19RoutineProofSum (numEq testLt)
open V19EmitProofFrames V19EmitProofLayout V19EmitProofLenses V19EmitProofField
open V19EmitProofFeed (Feed offset scratch)
open V19EmitProofRequest
open V19DecodeProofList (Commands)
open V19GateStream (rawStep encodeStep)
open V19ReadProofReverse (inverse inverse_map)
open V19RoutineProofRelease (literal)
open V19RoutineProofList (concatenate)
open V19EmitProofEnabled (around)
open V19EmitProofClean (Code)
open V19EmitProofProgram (Body)
open scoped Classical
noncomputable section
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r d n : X → ℕ} {u : X → Word}

def Built (r : X → ℕ) (u : X → Word) (l : ∀ x, Steps (d x)) :=
  Commands r u (fun x => (l x).map rawStep)

namespace Built

variable (input : Fits r u) {l m h : ∀ x, Steps (d x)}
include input

theorem append (L : Built r u l) (M : Built r u m) :
    Built r u (fun x => l x ++ m x) := by
  unfold Built
  simp only [List.map_append]
  exact concatenate input L M

theorem reverse (L : Built r u l) : Built r u (fun x => backward (l x)) := by
  unfold Built
  simp only [backward,inverse_map]
  exact inverse input L

theorem sandwich (L : Built r u l) (M : Built r u m) :
    Built r u (fun x => around (l x) (m x)) :=
  append input (append input L M) (reverse input L)

theorem step (H : Built r u h) (L : Built r u l) (M : Built r u m) :
    Built r u (fun x => V19EmitProofEnabled.step (h x) (l x) (m x)) :=
  append input (append input H (append input L M)) H

theorem nil : Built r u (fun x => ([] : Steps (d x))) := literal input [false]

theorem toggle {i : ∀ x, Fin (d x)} (I : Num r u (fun x => (i x).val)) :
    Built r u (fun x => [stepOf (.x (i x))]) :=
  V19SelectProofCommands.one input
    (V19SelectProofCommands.x input (f := fun _ => false) (literal input [false]) I)

theorem mix {i : ∀ x, Fin (d x)} (I : Num r u (fun x => (i x).val)) :
    Built r u (fun x => [stepOf (.h (i x))]) :=
  V19SelectProofCommands.one input
    (V19SelectProofCommands.h input (f := fun _ => false) (literal input [false]) I)

theorem hadamards {f : ∀ x, Fin (n x) → Fin (d x)}
    (N : Num r u n) (F : Given r u n (fun x i => ones (f x i).val)) :
    Built r u (fun x => V19EmitProofWalsh.wires (f x)) := by
  have h := room input N
  have B := V19SelectProofCommands.h h (a := fun i : Range n => (f i.1 i.2).val) (f := fun _ => false)
    (literal h [false]) F
  unfold Built
  simp only [V19EmitProofWalsh.wires,List.map_ofFn]
  exact V19RoutineProofData.vector (e := fun _ => encodeStep)
    (b := fun x i => rawStep (stepOf (.h (f x i)))) input N B

theorem sequence {f : ∀ x, Fin (n x) → Steps (d x)}
    (N : Num r u n) (F : Built (source n r) (extended n u) (fun i => f i.1 i.2)) :
    Built r u (fun x => V19EmitProofHistory.sequence (f x)) := by
  unfold Built
  simp only [V19EmitProofHistory.sequence,List.map_flatten,List.map_ofFn]
  exact V19RoutineProofData.many (e := fun _ => encodeStep)
    (a := fun x i => (f x i).map rawStep) input N F

theorem filter {C : ∀ x, Code (d x) (n x)} (N : Num r u n)
    (P : Built r u (fun x => (C x).prepare))
    (T : Built (source n r) (extended n u) (fun i => (C i.1).test i.2))
    (G : Built r u (fun x => (C x).grid))
    (H : Built r u (fun x => (C x).phase)) :
    Built r u (fun x => (C x).word) := by
  have f := append input (append input P (sequence (f := fun x => (C x).test) input N T)) G
  exact append input (append input f H) (reverse input f)

end Built

section
variable {p j w t b : ℕ} (f : Fin w ↪ Fin t) (a : ℕ) (affine : ∀ i, (f i).val = a+i.val)

include affine in
theorem location (i : Fin (p+j+w+2)) :
    (wires p j b f i).val =
      if i.val < p+j then i.val else if i.val < p+j+w then i.val+a else i.val+t-w := by
  refine Fin.addCases (fun l => ?_) (fun l => ?_) i
  · refine Fin.addCases (fun x => ?_) (fun y => ?_) l
    · simp [wires,V19EmitProofField.joined]
    · simp [wires,V19EmitProofField.joined,affine]
      omega
  · simp [wires,V19EmitProofField.joined]
    split_ifs <;> omega

end

variable {z : X → Design} (S : Sizes r u z)
include S

attribute [local irreducible] V19EmitProofCalls.capacity
set_option maxHeartbeats 1600000 in
theorem sender (A : Sender r u z)
    {f : ∀ x, Fin (z x).w ↪ Fin (z x).t} (F : Offset r u f) :
    Built r u (fun x => body (z x).setup (z x).pad (f x)) := by
  have L := plus S.input S.front S.row
  have N := plus S.input L (number S.input 2)
  refine V19WireProofCommands.commands
    (fun x => wires (z x).p (z x).j (z x).pad (f x))
    (fun x => V19RowProof.word (z x).setup) S.input N (V19EmitProofFeed.wires S) ?_ A
  obtain ⟨a,B,eq⟩ := F.base
  have h := room S.input N
  have I := index S.input N
  have add := plus h I (lift S.input N B)
  have tail := minus h (plus h I (lift S.input N S.fields)) (lift S.input N S.row)
  have res := testLt h I (lift S.input N S.front) I
    (testLt h I (lift S.input N L) add tail)
  exact numEq res (g := fun i =>
    (wires (z i.1).p (z i.1).j (z i.1).pad (f i.1) i.2).val) (fun i =>
      (location (p := (z i.1).p) (j := (z i.1).j) (b := (z i.1).pad) (f i.1) (a i.1) (eq i.1) i.2).symm)

theorem mix {f : ∀ x, Fin (n x) ↪ Fin (z x).t} (F : Offset r u f) :
    Built r u (fun x => V19EmitProofWalsh.wires
      (coordinates (z x).p (z x).j (z x).pad (f x))) :=
  Built.hadamards (f := fun x => coordinates (z x).p (z x).j (z x).pad (f x))
    S.input F.width (offset S F)

theorem single {f : ∀ x, Fin (n x) ↪ Fin (z x).t} (F : Offset r u f)
    {i : ∀ x, Fin (n x)} (I : Num r u (fun x => (i x).val)) :
    Built r u (fun x => [stepOf (.h (coordinates (z x).p (z x).j (z x).pad (f x) (i x)))]) :=
  Built.mix (i := fun x => coordinates (z x).p (z x).j (z x).pad (f x) (i x))
    S.input (plus S.input S.front (F.point S.input (i := i) I))

theorem phase {R : ∀ x, Request (z x).δ} (F : Feed r u R)
    (h : ∀ x, (R x).space ≤ (z x).pad) :
    Built r u (fun x => (R x).word (z x).pad) :=
  F.word S.input S.data (scratch S) h

end
end OwfCommit.V19EmitProofWords
