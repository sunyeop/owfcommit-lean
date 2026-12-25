import V19TargetProofSchedule
import V19UniformCollisionRegistration
import V19UniformSender

/-! Uniform counters for the public recorder and its estimator. The powers of the label width are evaluated at their actual polynomial size, including exceptional small lengths. -/
namespace OwfCommit.V19TargetProofWidthsPublic

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofSum (logTwo numEq)
open V19PublicKey (Index)
open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)
open V19TargetProofSchedule (Num dyadic paddedCounts repetitions)
open V19PublicModelSchedule (paddedSlots stops trials)
open V19UniformCollisionRegistration (Request)
open V19UniformSender (interpreter)
open V19Parameters
open V19RoutineProofCompare
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2600
attribute [local irreducible] V19Grid.schedule

variable {X : Type} {r n : X → ℕ} {u : X → Word}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
    (q : ℕ+) (a : Request interpreter)

abbrev count (d : ℕ → ℕ) (q : ℕ+) (a : Request interpreter) :=
  V19MeasuredCHVFamily.width d a.extractionExponent (fun _ => q)

abbrev cutoff (m : ℕ) :=
  V19FiniteGateCompiler.precision I f m a.bindingExponent (count d q a m)

structure Widths (r : X → ℕ) (u : X → Word) (n : X → ℕ) : Prop where
  fingerprint : Num r u (fun x => count d q a (n x))
  stops : Num r u (fun x => V19PublicModelSchedule.stops I f (n x) a.bindingExponent)
  padded : Num r u (fun x => paddedSlots I f (n x))
  trials : Num r u (fun x => V19PublicModelSchedule.trials I f (n x) a.bindingExponent)
  precision : Num r u (fun x => cutoff I f q a (n x))
  pairs : Num r u (fun x => V19UniformEstimateCutoff.pairs (cutoff I f q a (n x)))

theorem indexCount (input : Fits r u) (N : Num r u n) :
    Num r u (fun x => V19ProtectedMiss.indicesAt (n x)) ∧
    Num r u (fun x => 2^(V19SourceExtraction.deficit (n x) + V19SourceExtraction.heavySlack (n x))) := by
  have D := logTwo input N
  have H : Num r u (fun x => 2^depth (n x)) :=
    V19QueryProofBinary.power input D (((const r 2).mul ((size input N).add (const r 1))).mono
      fun x => V19Cost.depth_power_bound (n x))
  have K : Num r u (fun x => 2^k (n x)) := by
    apply numEq (V19RoutineProofSum.testLt input (number input 1680) D H (number input (2^1680)))
    intro x
    change (if 1680 < depth (n x) then _ else _) = 2^max 1680 (depth (n x))
    by_cases h : 1680 < depth (n x)
    · rw [ite_eq_left h,max_eq_right h.le]
    · rw [ite_eq_right h,max_eq_left (Nat.le_of_not_lt h)]
  have idx : Num r u (fun x => 2^output (n x) 0) := by
    apply numEq (times input K (V19RoutineProofMul.power input H 37))
    intro x
    rw [output,Nat.sub_zero,pow_add,Nat.mul_comm 37,pow_mul]
  have A : Num r u (fun x => 2^V19SourceExtraction.deficit (n x)) := by
    apply numEq (times input (V19RoutineProofMul.power input H 2) (number input (2^4)))
    intro x
    rw [V19SourceExtraction.deficit,pow_add,Nat.mul_comm 2 (depth _),pow_mul]
  refine ⟨idx,?_⟩
  apply numEq (times input A (times input (times input A idx) (number input (2^2))))
  intro x
  rw [V19SourceExtraction.heavySlack,pow_add,pow_add,pow_add]

theorem sites (C : Code I) (W : WidthCode d) (input : Fits r u) (N : Num r u n) :
    Num r u (fun x => V19ProtectedMiss.sitesAt I f (n x)) :=
  times input (plus input (V19HonestProofPrograms.build f C W input N).root (number input 1))
    (V19RoutineProofLoop.septenary input (logTwo input N) (V19HonestProofCompute.bound7 input N))

theorem fingerprint (d : ℕ → ℕ) (q : ℕ+) (a : Request interpreter)
    (W : WidthCode d) (input : Fits r u) (N : Num r u n) :
    Num r u (fun x => count d q a (n x)) ∧
    Num r u (fun x => 2^count d q a (n x)) ∧ Num r u (fun x => V19ProtectedMiss.indicesAt (n x)) := by
  obtain ⟨I,H⟩ := indexCount input N
  have D := V19RoutineProofWidth.invoke W input N
  have O := V19HonestProofCompute.out input N (number input 0)
  have L : Num r u (fun x => V19SourceExtraction.labelWidth (n x) (d (n x))) :=
    plus input O (minus input (times input (number input 7) (maximum input N D)) O)
  have G : Num r u (fun x => V19SourceBudget.denominator (n x) (d (n x)) q) :=
    times input (times input (times input (number input q.val) I)
      (V19RoutineProofMul.power input L 2)) H
  have E := V19RoutineProofMul.power input (plus input N (number input 1))
    (2*(a.extractionExponent+2))
  have A := times input (times input (number input 2) G) E
  refine ⟨logTwo input A,dyadic input A ?_,I⟩
  intro x
  have h := V19SourceBudget.denominator_pos (n x) (d (n x)) q
  positivity

theorem widths (C : Code I) (W : WidthCode d) (input : Fits r u) (N : Num r u n) :
    Widths I f q a r u n := by
  have one := number input 1
  have next := plus input N one
  have power := V19RoutineProofMul.power input next a.bindingExponent
  obtain ⟨pub,rep⟩ := paddedCounts f C W input N
  have scale := times input (V19RoutineProofMul.power input pub 2)
    (V19RoutineProofMul.power input next (a.bindingExponent+a.bindingExponent))
  have trial : Num r u (fun x => trials I f (n x) a.bindingExponent) :=
    V19TargetProofSchedule.slots f C W a.bindingExponent input N
  have actual := sites I f C W input N
  have pad : Num r u (fun x => paddedSlots I f (n x)) :=
    dyadic input actual (fun x => by
      change 0 < V19ProtectedMiss.sitesAt I f (n x)
      unfold V19ProtectedMiss.sitesAt
      positivity)
  have stop : Num r u (fun x => stops I f (n x) a.bindingExponent) := by
    have A := times input (number input 64) (plus input trial one)
    have B := times input (times input (times input A rep) pad) actual
    exact dyadic input (plus input (times input B scale) one) (fun _ => Nat.succ_pos _)
  obtain ⟨bits,range,index⟩ := fingerprint d q a W input N
  have K := plus input (times input index range) one
  have P : Num r u (fun x => cutoff I f q a (n x)) := by
    have left := times input (times input (number input 128) pub) (repetitions f C W input N)
    have mid := times input left (plus input (plus input stop trial) one)
    exact times input (times input mid (plus input K (number input 32))) power
  exact ⟨bits,stop,pad,trial,P,
    minus input (times input (number input 32) (V19RoutineProofMul.power input P 4)) one⟩

end
end OwfCommit.V19TargetProofWidthsPublic
