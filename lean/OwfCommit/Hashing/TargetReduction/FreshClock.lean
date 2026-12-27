import OwfCommit.Hashing.TargetReduction.FreshSteps

/-! Generate the next gate by dividing the elapsed time by the cycle duration, with a separate branch for the final estimate. -/
namespace OwfCommit.TargetReductionFreshClock

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmBit
open GateArithmeticPacket (cat)
open WordAlgorithmPredicate (branch natLt)
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable
open HonestImplementationBits (width)
open TargetReductionSchedule (Num BitCode)
open RecorderControllerCodec (cell)
open FairTapeMachine (append append_cells)
open MeasuredProgramSpec (record)
open MeasuredProgramPlan (Plan)
open ResponseSamplerData (Serves Access Slots)
open ResponseSamplerCompose (transform thenDo)
open ResponseSamplerLocal (bind constant)
open RootCircuitPlan (steps stopped pick)
open TrialSubspace (Run)
open RootCircuitRead (singleCycle)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

open VerifierInputList (Commands)
open VerifierInputLoad (gatesOf)
open TargetReductionFreshSteps (during finalTick)

variable {X : Type} {r k d c l j : X → ℕ} {u : X → Word}
    {E A : X → Type}
    {C : ∀ x, Plan (E x × Option (A x)) (d x) (k x)}
    {L : ∀ x, Plan (E x) (d x) (k x)}
    {ec : ∀ x, E x × Option (A x) → Word} {el : ∀ x, E x → Word}
    {h : ∀ x, List (Bits (k x))}

theorem issue (H : Fits r u) (K : Num r u k) (T : Num r u c) (J : Num r u j)
    (S : Serves r u C c ec) (F : Serves r u L l el)
    (D : Slots r u h) (bound : ∀ x, (h x).length < j x*c x+l x) :
    Commands r u (fun x => gatesOf ((steps (C x) (c x) (L x) (j x)).word (h x))) := by
  have limit := times H J T
  apply branch H (natLt H D.count limit)
  · let p := fun i : {x // (h x).length < j x*c x} => i.val
    let G := (Access.same H).restrict p
    let a := fun i => (h (p i)).length / c (p i)
    have pos (i) : 0 < c (p i) := Nat.pos_of_mul_pos_left
      ((Nat.zero_le (h (p i)).length).trans_lt i.property)
    have lo (i) : a i*c (p i) ≤ (h (p i)).length := Nat.div_mul_le_self _ _
    have hi (i) : (h (p i)).length < (a i+1)*c (p i) :=
      (Nat.div_lt_iff_lt_mul (pos i)).mp (Nat.lt_succ_self _)
    have inside (i) : a i < j (p i) := (Nat.div_lt_iff_lt_mul (pos i)).mpr i.property
    have period := T.restrict p
    have I := WordAlgorithmSum.floor G.fit (D.restrict p).count period
    have tail := ((D.restrict p).split G.fit (K.restrict p) (times G.fit I period) lo).2
    have e (i) : ((h (p i)).drop (a i*c (p i))).length < c (p i) := by
      rw [List.length_drop]
      have hi' := hi i
      rw [Nat.succ_mul] at hi'
      have lo' := lo i
      omega
    apply (S.command p _ G tail e).output
    intro i
    exact congrArg (fun w => WordAlgorithmSequence.serial GateStream.encodeStep
      (gatesOf (d := d (p i)) w))
      (during (C (p i)) _ (L (p i)) _ _ _ (inside i) (lo i) (hi i)).symm
  · let p := fun i : {x // ¬ (h x).length < j x*c x} => i.val
    let G := (Access.same H).restrict p
    have lo (i) : j (p i)*c (p i) ≤ (h (p i)).length := Nat.le_of_not_lt i.property
    have tail := ((D.restrict p).split G.fit (K.restrict p) (limit.restrict p) lo).2
    have e (i) : ((h (p i)).drop (j (p i)*c (p i))).length < l (p i) := by
      rw [List.length_drop]
      have hi := bound (p i)
      have lo' := lo i
      omega
    apply (F.command p _ G tail e).output
    intro i
    exact congrArg (fun w => WordAlgorithmSequence.serial GateStream.encodeStep
      (gatesOf (d := d (p i)) w))
      (finalTick (C (p i)) _ (L (p i)) _ _ (lo i)).symm

end
end OwfCommit.TargetReductionFreshClock
