import OwfCommit.Arguments.OpeningDevices.Sizes
import OwfCommit.Hashing.TargetReduction.WidthsPublic
import OwfCommit.Extraction.Tags.Arithmetic

/-! Compute the actual stop counts and precision of the installed recorder.
The only variable exponential factor used here is the public fingerprint
range, supplied explicitly or computed from the registered request. -/
namespace OwfCommit.OpeningDevice

open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub
open WordAlgorithmSum (numEq)
open PublicHashKey (Index)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open TargetReductionSchedule (Num dyadic paddedCounts repetitions)
open TargetReductionWidthsPublic (indexCount sites fingerprint)
open PublicModelSchedule (paddedSlots stops trials)
open UniformCollisionRegistration (Request)
open SenderMachine (interpreter)
open RootScheduledSetup (Parameters)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ProtocolGrid.schedule

variable {X : Type} {r n b : X → ℕ} {u : X → Word} {d : ℕ → ℕ}
    {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    {h : ∀ x, (ProtocolGrid.schedule I.wire f).normal (n x) = true} {sign : Bool} {a : ℕ}

theorem sizes {G : ∀ x, Parameters I f (n x) (h x) sign a}
    (C : Code I) (W : WidthCode d) (input : Fits r u) (N : Num r u n)
    (B : Num r u b) (Y : Num r u (fun x => 2^b x)) :
    Sizes r u G b := by
  have one := number input 1
  have next := plus input N one
  have accuracy := WordAlgorithmMul.power input next a
  obtain ⟨pub,rep⟩ := paddedCounts f C W input N
  have scale := times input (WordAlgorithmMul.power input pub 2)
    (WordAlgorithmMul.power input next (a+a))
  have trial : Num r u (fun x => trials I f (n x) a) :=
    TargetReductionSchedule.slots f C W a input N
  have actual := sites I f C W input N
  have pad : Num r u (fun x => paddedSlots I f (n x)) :=
    dyadic input actual (fun x => by
      change 0 < ProtectedMiss.sitesAt I f (n x)
      unfold ProtectedMiss.sitesAt
      positivity)
  have stop : Num r u (fun x => stops I f (n x) a) := by
    have allowance := times input (number input 64) (plus input trial one)
    have total := times input (times input (times input allowance rep) pad) actual
    exact dyadic input (plus input (times input total scale) one) (fun _ => Nat.succ_pos _)
  have range := plus input (times input (indexCount input N).1 Y) one
  have precision : Num r u (fun x => (G x).precision (b x)) := by
    have left := times input (times input (number input 128) pub) (repetitions f C W input N)
    have mid := times input left (plus input (plus input stop trial) one)
    exact times input (times input mid (plus input range (number input 32))) accuracy
  have D := WordAlgorithmWidth.invoke W input N
  have out := HonestImplementationCompute.out input N (number input 0)
  have scheduled := fun x => (((G x).setup (b x)).input (b x)).native.scheduled
  exact ⟨precision,
    minus input (times input (number input 32) (WordAlgorithmMul.power input precision 4)) one,
    numEq stop (fun x => (scheduled x).2.1.symm),
    numEq pad (fun x => (scheduled x).2.2.symm),
    plus input D (times input (number input 2) B),out,
    SourceTag.pivots_code input N D⟩

theorem registeredSizes (I : Index F) (f : FunctionFamily d)
    (q : ℕ+) (A : Request interpreter)
    {h : ∀ x, (ProtocolGrid.schedule I.wire f).normal (n x) = true}
    (G : ∀ x, Parameters I f (n x) (h x) sign A.bindingExponent)
    (C : Code I) (W : WidthCode d) (input : Fits r u) (N : Num r u n) :
    Sizes r u G (fun x => TargetReductionWidthsPublic.count d q A (n x)) := by
  obtain ⟨B,Y,_⟩ := fingerprint d q A W input N
  exact sizes C W input N B Y

end
end OwfCommit.OpeningDevice
