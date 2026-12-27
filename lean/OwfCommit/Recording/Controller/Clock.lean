import OwfCommit.Recording.Controller.Choose
import OwfCommit.Hashing.TargetReduction.Active

/-! Arithmetic timing of both stages. Reindex the public answer clock by
the number of remaining parent rounds to recognize the source clock. -/
namespace OwfCommit.RecorderControllerClock

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit RecorderControllerCodec
open TargetReductionSchedule (Num)
open PublicHashKey IndexedWireHash
open WordAlgorithmPredicate (natEq Checks iteWord)
open RecorderControllerErase (sourceSite rootSite)
open PrivateStopping (scheduled componentActive)
open HonestImplementationPrograms (build)
open HonestImplementationCompute
open FairTapeMachine (WidthCode)
open OrderedRecorder
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} (f : FunctionFamily d)
local notation "S" => ProtocolGrid.schedule I.wire f

def rounds (I : Index F) (f : FunctionFamily d) (n : ℕ) :=
  ((ProtocolGrid.schedule I.wire f).inputPred n+1) * 7^(ThresholdParameters.depth n) *
    (2 * (7 * max n (d n) - ThresholdParameters.output n 0))

theorem retime {m : ℕ} (normal : (S).normal m = true) (j : ℕ) :
    sourceAt S m (SourceClock.native I.wire f m normal) j =
      scheduled S m (j + ((S).firstRounds m - rounds I f m) + 1) := by
  let clk := SourceClock.native I.wire f m normal
  have shift (i : Fin ((S).copies.count m)) :
      BranchExecution.answerAt S m i =
        clk.tick i + ((S).firstRounds m - rounds I f m) + 1 := by
    have le := clk.le_mask i
    change i.val * (S).copies.span m + SourceCompletion.sourceRounds I.wire f m normal i ≤
      i.val * (S).copies.span m + (S).firstRounds m at le
    change i.val * (S).copies.span m + (S).firstRounds m + 1 =
      i.val * (S).copies.span m + SourceCompletion.sourceRounds I.wire f m normal i +
        ((S).firstRounds m - rounds I f m) + 1
    rw [show SourceCompletion.sourceRounds I.wire f m normal i = rounds I f m from
      SourceCompletion.sourceRounds_eq I.wire f m normal i] at le ⊢
    omega
  change sourceAt S m clk j = _
  cases h : sourceAt S m clk j with
  | some i =>
    have e := PrivateStopping.scheduled_answer S m i
    rw [shift,sourceAt_some S m clk h] at e
    exact e.symm
  | none =>
    symm
    cases q : scheduled S m (j + ((S).firstRounds m - rounds I f m) + 1) with
    | none => rfl
    | some i =>
      have eq := PrivateStopping.scheduled_some S m q
      rw [shift] at eq
      have tick : clk.tick i = j := by omega
      have v := sourceAt_tick S m clk i
      rw [tick,h] at v
      contradiction

variable {X : Type} {r n p : X → ℕ} {u : X → Word}
    (C : Code I) (W : WidthCode d)

include C W

theorem filtered
    {c : ∀ x, Fin ((S).componentsPred (n x)+1)}
    (h : Fits r u) (N : Num r u n) (P : Num r u p)
    (B : Num r u (fun x => (c x).val)) :
    let s := fun x => (scheduled S (n x) (p x)).filter (componentActive S (n x) (c x))
    Computes r u (fun x => [(s x).isSome]) ∧
    Num r u (fun x => ((s x).map Fin.val).getD 0) := by
  obtain ⟨valid,addr⟩ := TargetReductionActive.scheduled f C W h N P
  have seen : Checks r u (fun x => (scheduled S (n x) (p x)).isSome = true) := by
    apply valid.output
    intro x
    simp
  have test := WordAlgorithmPredicate.and h seen (natEq h
    (WordAlgorithmSum.floor h addr (build f C W h N).repetitions) B)
  dsimp only
  constructor
  · apply test.output
    intro x
    unfold TargetReductionActive.address
    cases q : scheduled S (n x) (p x) with
    | none => simp [q]
    | some i =>
      have eq : i.val / ((S).repetitionsPred (n x)+1) = ((S).copies.pair (n x) i).1.val := rfl
      by_cases e : ((S).copies.pair (n x) i).1 = c x <;>
        simp [q,componentActive,Option.filter,eq,Fin.val_inj,e]
  · apply (iteWord h test addr (number h 0)).output
    intro x
    unfold TargetReductionActive.address
    cases q : scheduled S (n x) (p x) with
    | none => simp [q,digits]
    | some i =>
      have eq : i.val / ((S).repetitionsPred (n x)+1) = ((S).copies.pair (n x) i).1.val := rfl
      by_cases e : ((S).copies.pair (n x) i).1 = c x <;>
        simp [q,digits,componentActive,Option.filter,eq,Fin.val_inj,e]

theorem post
    {c : ∀ x, Fin ((S).componentsPred (n x)+1)}
    (h : Fits r u) (N : Num r u n) (P : Num r u p)
    (B : Num r u (fun x => (c x).val)) :
    let s := fun x => rootSite (I := I) (f := f) (c x) (p x)
    Computes r u (fun x => [(s x).isSome]) ∧
    Num r u (fun x => ((s x).map Fin.val).getD 0) :=
  filtered f C W (c := c) h N (plus h P (number h 1)) B

theorem count (h : Fits r u) (N : Num r u n) :
    Num r u (fun x => rounds I f (n x)) := by
  have D := WordAlgorithmWidth.invoke W h N
  have leaf := times h (number h 7) (maximum h N D)
  have pow := septenary h (WordAlgorithmSum.logTwo h N) (bound7 h N)
  exact times h (times h (plus h (build f C W h N).root (number h 1)) pow)
    (times h (number h 2) (minus h leaf (out h N (number h 0))))

theorem capture
    {c : ∀ x, Fin ((S).componentsPred (n x)+1)}
    (normal : ∀ x, (S).normal (n x) = true)
    (h : Fits r u) (N : Num r u n) (P : Num r u p)
    (B : Num r u (fun x => (c x).val)) :
    let s := fun x => sourceSite (I := I) (f := f) (normal := normal x) (c x) (p x)
    Computes r u (fun x => [(s x).isSome]) ∧
    Num r u (fun x => ((s x).map Fin.val).getD 0) := by
  have v := plus h (plus h P (minus h (build f C W h N).first (count f C W h N))) (number h 1)
  dsimp only [sourceSite]
  simp only [retime f]
  exact filtered f C W (c := c) h N v B

theorem mask {i : ∀ x, Fin ((S).copies.count (n x))} (h : Fits r u)
    (N : Num r u n) (J : Num r u (fun x => (i x).val)) :
    Num r u (fun x => PreKeyExecution.boundary S (n x) (i x)) :=
  plus h (times h J (build f C W h N).span) (build f C W h N).first

end
end OwfCommit.RecorderControllerClock
