import OwfCommit.Hashing.TargetReduction.Schedule
import OwfCommit.Recording.ResponseSampler.Select

/-! Decode both public selector fields on a single tape. Padded ranks return a false flag with zero data, and a valid pair selects precisely the repetition inside its own component. -/
namespace OwfCommit.TargetReductionSelect

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticTable (room lift index source extended)
open GateArithmeticPacket (cat)
open HonestImplementationBits (dot width)
open TwoPhaseCommitment (splitTape)
open PublicHashKey (Index)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open WordAlgorithmSum (logTwo numEq)
open PendingSelection (padded)
open HonestImplementationPrograms (build)
open OrderedPublic (publicCount repetitionCount)
open TargetReductionSchedule (components repetitions Num BitCode)
open PooledInverterSynthesis (Tape rank_eq)
open WordAlgorithmPredicate (natLt iteWord)
open PendingSelection (decodePosition)
open PermutationDecoder (binary)
open MarkedDecomposition (componentCopies)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n : X → ℕ} {u : X → Word}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F}
    (f : FunctionFamily d) (C : Code I) (W : WidthCode d)

local notation "S" => ProtocolGrid.schedule I.wire f

abbrev chosen (I : Index F) (f : FunctionFamily d) (m : ℕ) (t : Tape I f m) :=
  PooledInverterSynthesis.decode I f m t

def first (I : Index F) (f : FunctionFamily d) (m : ℕ) (t : Tape I f m) :=
  ((chosen I f m t).map fun p => p.1.val).getD 0

def second (I : Index F) (f : FunctionFamily d) (m : ℕ) (t : Tape I f m) :=
  ((chosen I f m t).map fun p => p.2.val).getD 0

def split (I : Index F) (f : FunctionFamily d) (m : ℕ) :=
  splitTape (Nat.clog 2 ((ProtocolGrid.schedule I.wire f).componentsPred m + 1))
    (Nat.clog 2 ((ProtocolGrid.schedule I.wire f).repetitionsPred m + 1))

def ranks (I : Index F) (f : FunctionFamily d) (m : ℕ) (t : Tape I f m) : ℕ × ℕ :=
  let p := split I f m t
  ((binary _ p.1).val,(binary _ p.2).val)

abbrev inside (I : Index F) (f : FunctionFamily d) (m : ℕ) (t : Tape I f m) : Prop :=
  (ranks I f m t).1 < (ProtocolGrid.schedule I.wire f).componentsPred m + 1 ∧
    (ranks I f m t).2 < (ProtocolGrid.schedule I.wire f).repetitionsPred m + 1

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
    unfold chosen PooledInverterSynthesis.decode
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
  obtain ⟨U,V⟩ := NormalizationInput.pieces (v := t)
    (a := fun x => Nat.clog 2 ((S).componentsPred (n x)+1)) h (logTwo h B) T
  exact ⟨ResponseSamplerSelect.rank h A U,ResponseSamplerSelect.rank h B V⟩

theorem decode {t : ∀ x, Tape I f (n x)}
    (h : Fits r u) (N : Num r u n) (T : BitCode r u t) :
    Computes r u (fun x => [(PooledInverterSynthesis.decode I f (n x) (t x)).isSome]) ∧
    Num r u (fun x => first I f (n x) (t x)) ∧ Num r u (fun x => second I f (n x) (t x)) := by
  obtain ⟨A,B⟩ := rank_code f C W (t := t) h N T
  have U := natLt h A (components f C W h N)
  have V := natLt h B (repetitions f C W h N)
  have L : WordAlgorithmPredicate.Checks r u (fun x => inside I f (n x) (t x)) :=
    WordAlgorithmPredicate.and h U V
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
end OwfCommit.TargetReductionSelect
