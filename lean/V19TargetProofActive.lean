import V19TargetProofSchedule

/-! Decide component membership and the exact public stopping schedule by arithmetic. The decoder handles every round index, including rounds outside all copies. -/
namespace OwfCommit.V19TargetProofActive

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
open V19RoutineProofPredicate (Checks natLt natEq iteWord)
open TwoPhaseCommitment (Schedule)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable (A : Schedule) (m p : ℕ)

def address : ℕ := ((V19PrivateStopping.scheduled A m p).map Fin.val).getD 0

def raw : ℕ := (p - 1 - A.firstRounds m) / A.copies.span m

abbrev live : Prop :=
  raw A m p < A.copies.count m ∧ raw A m p * A.copies.span m + A.firstRounds m + 1 = p

theorem raw_of_some {i : Fin (A.copies.count m)}
    (yes : V19PrivateStopping.scheduled A m p = some i) :
    raw A m p = i.val ∧ live A m p := by
  have eq := V19PrivateStopping.scheduled_some A m yes
  change i.val * A.copies.span m + A.firstRounds m + 1 = p at eq
  have j : raw A m p = i.val := by
    rw [raw,← eq,Nat.add_sub_cancel,Nat.add_sub_cancel]
    exact Nat.mul_div_cancel i.val (Nat.zero_lt_succ _)
  refine ⟨j,?_⟩
  unfold live
  rw [j]
  exact ⟨i.isLt,eq⟩

theorem of_live (yes : live A m p) :
    V19PrivateStopping.scheduled A m p = some ⟨raw A m p,yes.1⟩ := by
  let i : Fin (A.copies.count m) := ⟨raw A m p,yes.1⟩
  have e := V19PrivateStopping.scheduled_answer A m i
  change V19PrivateStopping.scheduled A m
    (raw A m p * A.copies.span m + A.firstRounds m + 1) = some i at e
  rw [yes.2] at e
  exact e

theorem checked :
    (V19PrivateStopping.scheduled A m p).isSome = decide (live A m p) ∧
    address A m p = if live A m p then raw A m p else 0 := by
  by_cases h : live A m p
  · simp [address,h,of_live A m p h]
  · have e : V19PrivateStopping.scheduled A m p = none := by
      cases c : V19PrivateStopping.scheduled A m p with
      | none => rfl
      | some i => exact (h (raw_of_some A m p c).2).elim
    simp [address,h,e]

variable {X : Type} {r n : X → ℕ} {u : X → Word}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F}
    (f : FunctionFamily d) (C : Code I) (W : WidthCode d)

local notation "S" => V19Grid.schedule I.wire f

include C W

theorem componentActive {c : ∀ x, Fin ((S).componentsPred (n x)+1)}
    {i : ∀ x, Fin ((S).copies.count (n x))}
    (h : Fits r u) (N : Num r u n)
    (B : Num r u (fun x => (c x).val)) (J : Num r u (fun x => (i x).val)) :
    Computes r u (fun x => [V19PrivateStopping.componentActive S (n x) (c x) (i x)]) := by
  have U : Num r u (fun x => ((S).copies.pair (n x) (i x)).1.val) :=
    V19RoutineProofSum.floor h J (repetitions f C W h N)
  apply (natEq h U B).output
  intro x
  by_cases z : ((S).copies.pair (n x) (i x)).1 = c x <;>
    simp [V19PrivateStopping.componentActive,Fin.val_inj,z]

variable {p : X → ℕ}

theorem scheduled (h : Fits r u) (N : Num r u n) (P : Num r u p) :
    Computes r u (fun x => [(V19PrivateStopping.scheduled S (n x) (p x)).isSome]) ∧
    Num r u (fun x => address S (n x) (p x)) := by
  have D := build f C W h N
  have O := number h 1
  have V : Num r u (fun x => raw S (n x) (p x)) :=
    V19RoutineProofSum.floor h (minus h (minus h P O) D.first) D.span
  have U := natEq h (plus h (plus h (times h V D.span) D.first) O) P
  have L : Checks r u (fun x => live S (n x) (p x)) :=
    V19RoutineProofPredicate.and h (natLt h V D.count) U
  refine ⟨L.output (fun x => congrArg (fun b => [b]) (checked S (n x) (p x)).1.symm),?_⟩
  apply (iteWord h L V (number h 0)).output
  intro x
  simp only [digits,(checked S (n x) (p x)).2]
  split <;> rfl

theorem scheduled_some {i : ∀ x, Fin ((S).copies.count (n x))}
    (h : Fits r u) (N : Num r u n) (P : Num r u p)
    (valid : ∀ x, V19PrivateStopping.scheduled S (n x) (p x) = some (i x)) :
    Num r u (fun x => (i x).val) :=
  numEq (scheduled f C W h N P).2 fun x => by simp [address,valid x]

end
end OwfCommit.V19TargetProofActive
