import OwfCommit.Hashing.TargetReduction.Calibration
import OwfCommit.Circuits.ControllerBounds.Bounds
import OwfCommit.Recording.Controller.Covers
import OwfCommit.Opening.SenderCircuit.Uniform

/-! A computable common quota covers each reachable prefix and current mask packet. It accounts for the whole transcript and both bounded observer outputs. -/
namespace OwfCommit.TargetReductionCap

open WordAlgorithmCalc WordAlgorithmJoin WordAlgorithmMul WordAlgorithmRelease
open UniformCollisionRegistration (Request)
open SenderMachine (interpreter Program)
open LengthNormalization (Secure)
open PublicHashKey (Index)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open TargetReductionSchedule (Num)
open TargetReductionRequest (cutoff)
open ResponseSamplerFlow (size message)
open ResponseSamplerRoutines (Domain source)
open PublicTheorem (protocol)
open ControllerBoundBounds (quota tree_small mask_small)
open RecorderControllerGuard (Covers)
open WordAlgorithmTrace (record)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

set_option maxRecDepth 3000
set_option quotPrecheck false
attribute [local irreducible] ProtocolGrid.schedule ExchangeGrammar.rule

theorem monotone (A : Program) (n : ℕ) {i j B D : ℕ} (le : i ≤ j) (bound : B ≤ D) :
    quota A n i B ≤ quota A n j D := by
  have h : i * (4*B+3) ≤ j * (4*D+3) := Nat.mul_le_mul le (by omega)
  unfold quota
  omega

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}
    (I : Index F) (f : FunctionFamily d) (a : Request interpreter)
    (N : ℕ) (large : cutoff I f ≤ N)

local notation "P" => protocol I.wire f
local notation "S" => ProtocolGrid.schedule I.wire f
local notation "R" => ExchangeGrammar.rule I.wire f

theorem covers (hf : Secure f) (C : Code I) (W : WidthCode d) :
    ∃ L : Domain I N → ℕ, Num size message L ∧
      ∀ x, Covers (source I f a large x) id (L x) := by
  obtain ⟨H,V⟩ := TargetReductionCalibration.input I N C
  obtain ⟨B,⟨c,e,major⟩,allowed⟩ := HonestImplementationTraffic.limits hf C W
  have total := (HonestImplementationPrograms.build f C W H V).total
  have fuel := (SenderCircuitUniform.sizes a.sender H V).2.2.1
  have one := number H 1
  have cap := times H (number H c) (WordAlgorithmMul.power H (plus H V one) e)
  have trace := times H total (plus H (times H (number H 4) cap) (number H 3))
  let L := fun x : Domain I N => quota a.sender (size x) ((P).rounds (size x)) (c*(size x+1)^e)
  refine ⟨L,plus H (plus H trace one) (times H (number H 2) fuel),?_⟩
  intro x
  have bound (j : ℕ) (hj : j < (P).rounds (size x)) :
      quota a.sender (size x) j (B (size x)) ≤ L x :=
    monotone _ _ hj.le (major (size x))
  constructor
  · intro j hj t u mem
    have h := (tree_small P a.sender S (size x) R j (allowed (size x)) mem).trans (bound j hj)
    change (record t).length ≤ L x+1 ∧ u.length ≤ L x+1
    omega
  · intro j hj t m u mem
    have h := (mask_small P a.sender S (size x) R j (allowed (size x)) mem).trans (bound j hj)
    change (record t).length ≤ L x+1 ∧ m.length ≤ L x+1 ∧ u.length ≤ L x+1
    omega

end
end OwfCommit.TargetReductionCap
