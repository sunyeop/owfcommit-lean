import V19ResponderProofWidth
import V19ResponderProofSelect
import V19ResponderProofGuard

/-! Classical uniformity of the index check and both shift operations. -/
namespace OwfCommit.V19ResponderProofCompute

open Filter NativeTargetHash
open V19PublicKey (Index)
open V19FairTapeMachine (Code append WidthCode)
open V19UniformInverter (backend)
open V19LengthProofRead (observe)
open scoped Classical ENNReal

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofFlush V19RoutineProofGrowth V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofPacket (cat)
open V19HonestProofBits (len width)
open V19ResponderProofLaw V19ResponderProofTrial V19ResponderProofWidth
open V19ResponderProofSelect (rank readBlock)
open V19ResponderProofGuard (Check)
open V19RoutineProofPredicate (natLt)
open V19PadProofInput (Uniform pieces)
open V19RoutineProofWidth (invoke)
open V19FairTapeMachine (append_cells)
open TwoPhaseCommitment (splitTape)

variable {F : Family} {I : Index F} (C : V19IndexedWireHash.Code I)

include C

theorem fields {X : Type} {r n : X → ℕ} {u : X → Word}
    {y : ∀ x, Bits (supplied I (n x))}
    (fit : Fits r u) (N : Computes r u (digits n)) (Y : Computes r u (fun x => List.ofFn (y x))) :
    Computes r u (fun x => List.ofFn (split I (n x) (y x)).1.1) ∧
    Computes r u (fun x => List.ofFn (split I (n x) (y x)).1.2) ∧
    Computes r u (digits fun x => (split I (n x) (y x)).2) := by
  have M := invoke (copiesCode C) fit N
  have D := invoke C.inputWidth fit N
  have Q := invoke (choiceCode C) fit N
  let z := fun x => splitTape (input I (n x)) (choice F (n x)) (y x)
  obtain ⟨Z,T⟩ := pieces (a := fun x => input I (n x)) (v := y) fit Q Y
  obtain ⟨K,B⟩ := pieces (a := fun x => I.length (n x)) (v := fun x => (z x).1) fit D Z
  exact ⟨K,B,rank (t := fun x => (z x).2) fit M T⟩

theorem valid : Check (active I) := by
  intro X r n u y fit N Y
  exact natLt fit (fields C (y := y) fit N Y).2.2 (invoke (copiesCode C) fit N)

theorem challenge : Uniform (d := fun n => supplied I n + F.width n) (e := input I)
    (fun n v => let p := splitTape (supplied I n) (F.width n) v; assign I n p.1 p.2) := by
  intro X r n u y fit N Y
  have M := invoke (copiesCode C) fit N
  have D := invoke C.inputWidth fit N
  have W := invoke (widthCode C) fit N
  let z := fun x => splitTape (supplied I (n x)) (F.width (n x)) (y x)
  obtain ⟨U,V⟩ := pieces (a := fun x => supplied I (n x)) (v := y) fit W Y
  obtain ⟨K,B,S⟩ := fields C (y := fun x => (z x).1) fit N U
  have L := readBlock (v := fun x => (z x).2) fit M D S V
  have H := xorWords fit L B
  apply (cat fit K H).output
  intro x
  dsimp only [assign]
  rw [append_cells]
  rfl

theorem candidate : Uniform (d := fun n => supplied I n + pairWidth F n) (e := F.input)
    (fun n v => let p := splitTape (supplied I n) (pairWidth F n) v; finish I n p.1 p.2) := by
  intro X r n u y fit N Y
  have M := invoke (copiesCode C) fit N
  have D := invoke C.inputWidth fit N
  have W := invoke (widthCode C) fit N
  let z := fun x => splitTape (supplied I (n x)) (pairWidth F (n x)) (y x)
  let t := fun x => splitTape (F.width (n x)) (F.width (n x)) (z x).2
  obtain ⟨U,V⟩ := pieces (a := fun x => supplied I (n x)) (v := y) fit (invoke (pairCode C) fit N) Y
  obtain ⟨P,Q⟩ := pieces (a := fun x => F.width (n x)) (v := fun x => (z x).2) fit W V
  obtain ⟨_,B,S⟩ := fields C (y := fun x => (z x).1) fit N U
  have L := readBlock (v := fun x => (t x).1) fit M D S P
  have R := readBlock (v := fun x => (t x).2) fit M D S Q
  exact xorWords fit R (xorWords fit L B)

end
end OwfCommit.V19ResponderProofCompute

