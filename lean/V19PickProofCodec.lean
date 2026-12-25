import V19TargetProofSchedule
import V19ResponderProofOption
import NativeIHSource

/-! The selected pair, source, and per-position tape are recorded in a single finite word with separately readable unary fields. -/
namespace OwfCommit.V19PickProofCodec

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofPair (pair pack)
open V19RoutineProofSequence (serial Data)
open V19RoutineProofSum (numEq)
open V19RoutineProofLoop V19RoutineProofTable
open V19CircuitProofTable (room source extended index)
open V19RoutineProofPredicate (branch natLt)
open V19ResponderProofData (Serves Access Slots)
open V19ResponderProofOption (encode)
open V19TargetProofSchedule (Num)
open NativeIHSource (Choice sampleChoice)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {T sites padded : ℕ}

def cells (t : Fin T → Fin padded) := List.ofFn (fun i => (t i).val)

def save (c : Choice T sites padded) : Word :=
  pack c.slots.1.val (pack c.slots.2.val (pack c.source.val (serial ones (cells c.tape))))

variable {X : Type} {r n m w : X → ℕ} {u : X → Word}
    {c : ∀ x, Choice (n x) (m x) (w x)}

theorem split {i : X → ℕ} {v : X → Word} (H : Fits r u) (B : Computes r u (pair i v)) :
    Num r u i ∧ Computes r u v :=
  ⟨B.seq (V19RoutineProofPair.head (fits_of_computes B H)),
    B.seq (V19RoutineProofPair.tail (fits_of_computes B H))⟩

theorem read (H : Fits r u) (B : Computes r u (fun x => save (c x))) :
    Num r u (fun x => (c x).slots.1.val) ∧ Num r u (fun x => (c x).slots.2.val) ∧
    Num r u (fun x => (c x).source.val) ∧
    Data r u (fun _ => ones) (fun x => cells (c x).tape) := by
  unfold save at B
  obtain ⟨A,B⟩ := split H B
  obtain ⟨D,B⟩ := split H B
  exact ⟨A,D,split H B⟩

theorem site (H : Fits r u) (B : Computes r u (fun x => save (c x))) :
    Num r u (fun x => (c x).site.val) := (read H B).2.2.1

theorem tape {i : ∀ x, Fin (n x)} (H : Fits r u) (B : Computes r u (fun x => save (c x)))
    (I : Num r u (fun x => (i x).val)) :
    Num r u (fun x => ((c x).tape (i x)).val) := by
  let j := fun x => Fin.cast (List.length_ofFn (f := fun a => ((c x).tape a).val)).symm (i x)
  apply (V19RoutineProofSequence.get (i := j) H (read H B).2.2.2 I).output
  intro x
  simp [cells,j,digits]

end
end OwfCommit.V19PickProofCodec
