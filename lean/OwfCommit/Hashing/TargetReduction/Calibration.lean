import OwfCommit.Hashing.TargetReduction.WidthsPublic
import OwfCommit.Recording.ResponseSampler.Routines
import OwfCommit.Recording.Controller.Local
import OwfCommit.Arguments.Initialization.Access
import OwfCommit.Recording.TrialSubspace.Slot

/-! A single computable width accommodates the tagged sender memory, both recorder clocks, and any extra requirement from the surrounding program. -/
namespace OwfCommit.TargetReductionCalibration

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmSum (logTwo numEq)
open PublicHashKey (Index)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open UniformCollisionRegistration (Request)
open SenderMachine (interpreter)
open ResponseSamplerRoutines (Domain source precision memory)
open ResponseSamplerTrial (supplied)
open ResponseSamplerWidth (suppliedCode)
open ResponseSamplerFlow (size message)
open TargetReductionRequest (cutoff)
open TargetReductionSchedule (Num)
open RecorderControllerSetup (installed)
open HonestImplementationWidth (polynomial)
open NormalizationInput (inputs)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1600000
set_option maxRecDepth 3500
set_option quotPrecheck false
attribute [local irreducible] ProtocolGrid.schedule ExchangeGrammar.rule

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}
    (I : Index F) (f : FunctionFamily d) (q : ℕ+) (a : Request interpreter)
    (N : ℕ) (large : cutoff I f ≤ N)

abbrev device (x : Domain I N) :=
  installed (source I f a large x) (precision (d := d) I q a x)

abbrev fuel (x : Domain I N) :=
  (source I f a large x).precision (precision (d := d) I q a x)

abbrev bits (x : Domain I N) :=
  TreeSourceExtraction.fingerprintBits (d (size x)) (precision (d := d) I q a x)

abbrev score (x : Domain I N) :=
  UniformEstimateCutoff.pairs (fuel I f q a N large x)

structure Data (j g : Domain I N → ℕ) : Prop where
  memory : Num size message (fun x => ResponseSamplerRoutines.memory I a x (j x) (g x))
  stops : Num size message (fun x => (device I f q a N large x).T)
  padded : Num size message (fun x => (device I f q a N large x).padded)
  trials : Num size message (fun x => (device I f q a N large x).W)
  seeds : Num size message (bits (d := d) I q a N)
  estimate : Num size message (fun x => 12*(score I f q a N large x + 1)+7)
  repair : Num size message (fun x => TrialSubspace.duration (fuel I f q a N large x))

variable (C : Code I) (W : WidthCode d) {floor j g : Domain I N → ℕ}

include C in
theorem input : Fits (@size (supplied I) N) message ∧ Num (@size (supplied I) N) message size := by
  obtain ⟨fit,n,_⟩ := inputs (polynomial (suppliedCode C))
  let p := fun x : Domain I N => x.val
  exact ⟨fit.restrict p,n.restrict p⟩

include C W

theorem data (J : Num size message j) (G : Num size message g) : Data I f q a N large j g := by
  obtain ⟨H,L⟩ := input I N C
  have U := TargetReductionWidthsPublic.widths I f q a C W H L
  have D := WordAlgorithmWidth.invoke W H L
  have P := ProverInitializationAccess.memoryWidth a.sender H L
  have two := number H 2
  have one := number H 1
  refine ⟨plus H (plus H (plus H P J) two) (plus H G two),?_,?_,?_,
    plus H D (times H two U.fingerprint),
    plus H (times H (number H 12) (plus H U.pairs one)) (number H 7),?_⟩
  · apply numEq U.stops
    intro x
    exact (Nat.sub_add_cancel (show 1 ≤ PublicModelSchedule.stops I f (size x)
      a.bindingExponent from Nat.succ_le_of_lt (by
        unfold PublicModelSchedule.stops PendingSelection.padded
        positivity))).symm
  · apply numEq U.padded
    intro x
    exact (Nat.sub_add_cancel (show 1 ≤ PublicModelSchedule.paddedSlots I f (size x)
      from Nat.succ_le_of_lt (by
        unfold PublicModelSchedule.paddedSlots PendingSelection.padded
        positivity))).symm
  · apply numEq U.trials
    intro x
    exact (Nat.sub_add_cancel (show 1 ≤ PublicModelSchedule.trials I f (size x)
      a.bindingExponent from Nat.succ_le_of_lt (by
        unfold PublicModelSchedule.trials PendingSelection.padded
        positivity))).symm
  · apply numEq (plus H (number H 9) (times H (number H 6) U.precision))
    exact fun x => (TrialSubspace.duration_eq (fuel I f q a N large x)).symm

theorem exists_width (F₀ : Num size message floor) (J : Num size message j)
    (G : Num size message g) :
    ∃ k : Domain I N → ℕ, Num size message k ∧ ∀ x,
      floor x ≤ k x ∧ 2*(j x+2) ≤ k x ∧ 2*(g x+2) ≤ k x ∧
      memory I a x (j x) (g x) ≤ k x ∧
      RecorderControllerLocal.Fits (source I f a large x) (precision (d := d) I q a x) (k x) := by
  have H := (input I N C).1
  have B := data I f q a N large C W J G
  have two := number H 2
  have A := times H two (plus H J two)
  have E := times H two (plus H G two)
  have T := logTwo H B.stops
  have Z := times H B.stops (logTwo H B.padded)
  have R := logTwo H B.trials
  have low := plus H (plus H F₀ A) (plus H E B.memory)
  have high := plus H (plus H T Z) (plus H B.seeds R)
  refine ⟨_,plus H low high,fun x => ?_⟩
  refine ⟨?_,?_,?_,?_,⟨?_,?_,?_,?_⟩⟩ <;> dsimp only [device,bits] <;> omega

end
end OwfCommit.TargetReductionCalibration
