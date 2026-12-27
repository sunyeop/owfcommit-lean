import OwfCommit.Recording.Construction.Input

/-! One program per precision, with a common uniform generator for all valid selectors. The averaging proof charges the remaining error only once. -/
namespace OwfCommit.RecorderConstructionCode

open ClassicalInteraction PublicHashKey NativeSenderOpening NativeCHVCompiler
open PooledInverterSynthesis InverterValidExecution
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin
open StackProgramCode (Word)
open MeasuredProgramSpec (Family Specification)
open MeasuredProgramEvents (score)
open UniformInverter (QuantumCode inputWord)
open InverterTapeTheorem (accepts success)
open Filter
open scoped Classical
open RecorderConstructionInput
open EffectBound (localRead)
open TapeSimulationClosure (explicit)
open private OwfCommit.InverterTapeTheorem.average_le from OwfCommit.OneWayness.InverterTapeTheorem
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
attribute [local irreducible] ProtocolGrid.schedule CHVIdealBound.LowerBound InverterTapeTheorem.family

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}

variable {I : Index F} {f : FunctionFamily d}
  (J : Interpreter) (reflectionFor : ∀ u : J.Program, Reflection (I := I) (f := f) J u)
  (ideal : ∃ (cfg : CHVDiscreteCut.Parameters) (δ : ℝ), 0 < δ ∧
    CHVIdealBound.LowerBound (I := I) (f := f) cfg δ)
  (u : J.Program) (sign : Bool) (k a : ℕ)

local notation "X" => Case I f
local notation "sec" => @Case.n _ _ I f
local notation "word" => @input _ _ I f
local notation "rows₀" => RowSynthesisFamily.rows J reflectionFor ideal u sign k a
local notation "run₀" => RowSynthesisFamily.read J reflectionFor ideal u sign k a
local notation "data₀" => localRead J reflectionFor ideal u sign k a

def reported (t : ℕ) (x : X) : PMF (Option (Bits x.n)) :=
  data₀ x.normal (rows₀ t x.n x.normal) x.slot.1 x.slot.2 x.y

theorem on_copy (t : ℕ) (x : X) :
    run₀ t x.n x.normal x.y (tape x) = reported J reflectionFor ideal u sign k a t x := by
  rw [RowSynthesisFamily.read,EffectBound.rowRun,tape,decode_encode]
  rfl

local notation "obs" => reported J reflectionFor ideal u sign k a
local notation "len" => RecorderConstructionInput.length I f

/-- One common uniform instruction generator operates on all valid words. -/
def Generated (t : ℕ) : Prop :=
  ∃ (p w c l : X → ℕ) (P : Family p w c sec),
    Specification sec word l P ∧
    ∀ x : X, success (f x.n) x.y (obs t x) ≤
      score (P x) (l x) (accepts (f x.n) x.y) + inversePower x.n t / 2

variable (out : Polynomial d) (hash : Polynomial F.input)
local notation "got" => Generated J reflectionFor ideal u sign k a

include out hash in
theorem compile (t : ℕ) (h : got t) :
    ∃ Q : QuantumCode len, ∀ x : X, success (f x.n) x.y (obs t x) ≤
      success (f x.n) x.y (Q.execute x.n (raw x)) + inversePower x.n t / 2 := by
  obtain ⟨p,w,c,l,P,spec,ok⟩ := h
  obtain ⟨Q,meas⟩ := MeasuredProgramCode.machine (d := len) (n := sec) (@raw _ _ I f) P
    (length_poly I f out hash) spec
  refine ⟨Q,fun x => ?_⟩
  exact (ok x).trans_eq (congrArg (· + inversePower x.n t / 2) (meas x _).symm)

theorem agreement (t : ℕ) (Q : QuantumCode len)
    (law : ∀ x : X, success (f x.n) x.y (obs t x) ≤
      success (f x.n) x.y (Q.execute x.n (raw x)) + inversePower x.n t / 2) :
    ∀ᶠ n in atTop, ∃ h : (ProtocolGrid.schedule I.wire f).normal n = true,
      validScore I f n (run₀ t n h) ≤
        validScore I f n (fun y tape => Q.execute n (tapeInput n y tape)) + inversePower n t / 2 := by
  filter_upwards [ThresholdParameters.eventual_normal] with n normal
  have h := (ProtocolGrid.normal_iff I.wire f n).mpr normal
  refine ⟨h,?_⟩
  rw [validScore_over_copies,validScore_over_copies]
  apply OwfCommit.InverterTapeTheorem.average_le
  intro z
  apply OwfCommit.InverterTapeTheorem.average_le
  intro p
  let x : X := ⟨n,h,f n z,p⟩
  have bound := law x
  rw [← on_copy] at bound
  exact bound

include out hash in
theorem code (h : ∀ t, got t) :
    Nonempty (AverageCode I f J reflectionFor ideal (explicit d) u sign k a) := by
  choose Q q using fun t => compile J reflectionFor ideal u sign k a out hash t (h t)
  exact ⟨RowSynthesisFamily.code J reflectionFor ideal u sign k a hash Q
    (fun t => agreement J reflectionFor ideal u sign k a t (Q t) (q t))⟩

end

end OwfCommit.RecorderConstructionCode
