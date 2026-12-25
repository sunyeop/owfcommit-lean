import V19TargetProofSchedule
import V19ResponderProofSelect

/-! Decode both public selector fields on a single tape. Padded ranks return a false flag with zero data, and a valid pair selects precisely the repetition inside its own component. -/
namespace OwfCommit.V19TargetProofSelect

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofTable (room lift index source extended)
open V19CircuitProofPacket (cat)
open V19HonestProofBits (dot width)
open TwoPhaseCommitment (splitTape)
open V19PublicKey (Index)
open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)
open V19RoutineProofSum (logTwo numEq)
open V19PendingSelection (padded)
open V19HonestProofPrograms (build)
open V19OrderedPublic (publicCount repetitionCount)
open V19TargetProofSchedule (components repetitions Num BitCode)
open V19PooledInverterSynthesis (Tape rank_eq)
open V19RoutineProofPredicate (natLt iteWord)
open V19PendingSelection (decodePosition)
open PermutationDecoder (binary)
open V19MarkedDecomposition (componentCopies)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n : X → ℕ} {u : X → Word}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F}
    (f : FunctionFamily d) (C : Code I) (W : WidthCode d)

local notation "S" => V19Grid.schedule I.wire f

abbrev chosen (I : Index F) (f : FunctionFamily d) (m : ℕ) (t : Tape I f m) :=
  V19PooledInverterSynthesis.decode I f m t

def first (I : Index F) (f : FunctionFamily d) (m : ℕ) (t : Tape I f m) :=
  ((chosen I f m t).map fun p => p.1.val).getD 0

def second (I : Index F) (f : FunctionFamily d) (m : ℕ) (t : Tape I f m) :=
  ((chosen I f m t).map fun p => p.2.val).getD 0

def split (I : Index F) (f : FunctionFamily d) (m : ℕ) :=
  splitTape (Nat.clog 2 ((V19Grid.schedule I.wire f).componentsPred m + 1))
    (Nat.clog 2 ((V19Grid.schedule I.wire f).repetitionsPred m + 1))

def ranks (I : Index F) (f : FunctionFamily d) (m : ℕ) (t : Tape I f m) : ℕ × ℕ :=
  let p := split I f m t
  ((binary _ p.1).val,(binary _ p.2).val)

abbrev inside (I : Index F) (f : FunctionFamily d) (m : ℕ) (t : Tape I f m) : Prop :=
  (ranks I f m t).1 < (V19Grid.schedule I.wire f).componentsPred m + 1 ∧
    (ranks I f m t).2 < (V19Grid.schedule I.wire f).repetitionsPred m + 1

theorem decoded (m : ℕ) (t : Tape I f m) :
    (chosen I f m t).isSome = decide (inside I f m t) ∧
    first I f m t = (if inside I f m t then (ranks I f m t).1 else 0) ∧
    second I f m t = (if inside I f m t then (ranks I f m t).2 else 0) := by
  let a := (S).componentsPred m + 1
  let b := (S).repetitionsPred m + 1
  let j := binary _ (split I f m t).1
  let k := binary _ (split I f m t).2
  have e : chosen I f m t = (decodePosition a j).bind (fun c =>
      (decodePosition b k).map fun i => (c,i)) := by
    unfold chosen V19PooledInverterSynthesis.decode
    simp only [rank_eq]
    rfl
  have h : inside I f m t ↔ j.val < a ∧ k.val < b := Iff.rfl
  unfold first second
  by_cases hj : j.val < a <;> by_cases hk : k.val < b <;>
    simp only [e,h,decodePosition,hj,hk] <;> simp
  exact ⟨rfl,rfl⟩

include C W

theorem component {c : ∀ x, Fin ((S).componentsPred (n x)+1)}
    {j : ∀ x, Fin ((S).repetitionsPred (n x)+1)}
    (h : Fits r u) (N : Num r u n)
    (A : Num r u (fun x => (c x).val)) (B : Num r u (fun x => (j x).val)) :
    Num r u (fun x => (componentCopies S (n x) (c x) (j x)).val) :=
  plus h B (times h (repetitions f C W h N) A)

theorem rank_code {t : ∀ x, Tape I f (n x)}
    (h : Fits r u) (N : Num r u n) (T : BitCode r u t) :
    Num r u (fun x => (ranks I f (n x) (t x)).1) ∧
    Num r u (fun x => (ranks I f (n x) (t x)).2) := by
  have A := components f C W h N
  have B := repetitions f C W h N
  obtain ⟨U,V⟩ := V19PadProofInput.pieces (v := t)
    (a := fun x => Nat.clog 2 ((S).componentsPred (n x)+1)) h (logTwo h B) T
  exact ⟨V19ResponderProofSelect.rank h A U,V19ResponderProofSelect.rank h B V⟩

theorem decode {t : ∀ x, Tape I f (n x)}
    (h : Fits r u) (N : Num r u n) (T : BitCode r u t) :
    Computes r u (fun x => [(V19PooledInverterSynthesis.decode I f (n x) (t x)).isSome]) ∧
    Num r u (fun x => first I f (n x) (t x)) ∧ Num r u (fun x => second I f (n x) (t x)) := by
  obtain ⟨A,B⟩ := rank_code f C W (t := t) h N T
  have U := natLt h A (components f C W h N)
  have V := natLt h B (repetitions f C W h N)
  have L : V19RoutineProofPredicate.Checks r u (fun x => inside I f (n x) (t x)) :=
    V19RoutineProofPredicate.and h U V
  refine ⟨L.output (fun x => congrArg (fun b => [b]) (decoded f (n x) (t x)).1.symm),?_,?_⟩
  · apply (iteWord h L A (number h 0)).output
    intro x
    simp only [digits,(decoded f (n x) (t x)).2.1]
    split <;> rfl
  · apply (iteWord h L B (number h 0)).output
    intro x
    simp only [digits,(decoded f (n x) (t x)).2.2]
    split <;> rfl

theorem selected {t : ∀ x, Tape I f (n x)}
    {c : ∀ x, Fin ((S).componentsPred (n x)+1)}
    {j : ∀ x, Fin ((S).repetitionsPred (n x)+1)}
    (h : Fits r u) (N : Num r u n) (T : BitCode r u t)
    (valid : ∀ x, chosen I f (n x) (t x) = some (c x,j x)) :
    Num r u (fun x => (c x).val) ∧ Num r u (fun x => (j x).val) ∧
    Num r u (fun x => (componentCopies S (n x) (c x) (j x)).val) := by
  obtain ⟨_,P,Q⟩ := decode f C W (t := t) h N T
  have A : Num r u (fun x => (c x).val) := numEq P fun x => by simp [first,valid x]
  have B : Num r u (fun x => (j x).val) := numEq Q fun x => by simp [second,valid x]
  exact ⟨A,B,component f C W (c := c) (j := j) h N A B⟩

end
end OwfCommit.V19TargetProofSelect
