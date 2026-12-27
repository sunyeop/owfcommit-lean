import OwfCommit.Recording.Construction.Assembled

/-! The uniform generator needs exact execution on a tail of valid inputs for each requested precision. Its cutoff may depend on that precision. -/
namespace OwfCommit.RecorderConstructionLarge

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
open RecorderConstructionCode (Generated reported)
open ResponseSamplerData (Serves)
open MeasuredProgramPlan (Bounded Plan eval)
open ResponseSamplerSeal (closedPlan)
open RecorderConstructionCode (on_copy)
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


abbrev Large (I : Index F) (f : FunctionFamily d) (N : ℕ) := {x : Case I f // N ≤ x.n}

def security (N : ℕ) (x : Large I f N) := x.val.n

def publicWord (N : ℕ) (x : Large I f N) := input x.val

local notation "sec" => @security _ _ I f
local notation "word" => @publicWord _ _ I f
local notation "obs" => reported J reflectionFor ideal u sign k a
local notation "run₀" => RowSynthesisFamily.read J reflectionFor ideal u sign k a
local notation "len" => RecorderConstructionInput.length I f

structure Realization (t N : ℕ) where
  p : Large I f N → ℕ
  w : Large I f N → ℕ
  time : Large I f N → ℕ
  run : ∀ x : Large I f N, Plan (Option (Bits x.val.n)) (2^p x) (w x)
  memory : Computes (sec N) (word N) (digits p)
  width : Computes (sec N) (word N) (digits w)
  clock : Computes (sec N) (word N) (digits time)
  bounded : ∀ x, Bounded (run x) (time x)
  uniform : Serves (sec N) (word N) run time (fun _ => MeasuredProgramSpec.record)
  exactScore : ∀ x, success (f x.val.n) x.val.y (obs t x.val) =
    score (fun _ : Bits 0 => run x) (time x) (accepts (f x.val.n) x.val.y)

variable (out : Polynomial d) (hash : Polynomial F.input)

theorem data (N : ℕ) (out : Polynomial d) (hash : Polynomial F.input) :
    Fits (sec N) (word N) ∧ Computes (sec N) (word N) (digits (sec N)) := by
  obtain ⟨fit,C,_⟩ := inputs I f out hash
  exact ⟨Poly.restrict fit (fun x : Large I f N => x.val),
    C.restrict (fun x : Large I f N => x.val)⟩

include out hash in
theorem compile (t N : ℕ) (B : Realization J reflectionFor ideal u sign k a t N) :
    ∃ Q : QuantumCode len, ∀ x : Large I f N, success (f x.val.n) x.val.y (obs t x.val) =
      success (f x.val.n) x.val.y (Q.execute x.val.n (raw x.val)) := by
  obtain ⟨fit,C⟩ := data (I := I) (f := f) N out hash
  let T : Family B.p B.w (fun _ => 0) (sec N) := fun x _ => B.run x
  let U : Family B.p B.w (fun _ => 0) (sec N) :=
    fun x _ => closedPlan (B.run x) (B.time x)
  have spec : Specification (sec N) (word N) B.time U :=
    ResponseSamplerSeal.spec (P := T) fit C B.memory B.width B.clock
      (number fit 0) C (fun x _ => B.bounded x) (fun _ _ access _ => B.uniform.pull access)
  obtain ⟨Q,meas⟩ := MeasuredProgramCode.machine (d := len) (n := sec N) (fun x => raw x.val) U
    (length_poly I f out hash) spec
  refine ⟨Q,fun x => ?_⟩
  rw [B.exactScore]
  refine Eq.trans ?_ (meas x (accepts (f x.val.n) x.val.y)).symm
  unfold score U
  simp only [ResponseSamplerSeal.law (B.run x) (B.time x) (B.time x) [] (by simp)]

theorem agreement (t N : ℕ) (Q : QuantumCode len)
    (law : ∀ x : Large I f N, success (f x.val.n) x.val.y (obs t x.val) =
      success (f x.val.n) x.val.y (Q.execute x.val.n (raw x.val))) :
    ∀ᶠ n in atTop, ∃ h : (ProtocolGrid.schedule I.wire f).normal n = true,
      validScore I f n (run₀ t n h) ≤
        validScore I f n (fun y tape => Q.execute n (tapeInput n y tape)) + inversePower n t / 2 := by
  filter_upwards [ThresholdParameters.eventual_normal,eventually_ge_atTop N] with n normal large
  have h := (ProtocolGrid.normal_iff I.wire f n).mpr normal
  refine ⟨h,?_⟩
  rw [validScore_over_copies,validScore_over_copies]
  apply OwfCommit.InverterTapeTheorem.average_le
  intro z
  apply OwfCommit.InverterTapeTheorem.average_le
  intro p
  let x : Case I f := ⟨n,h,f n z,p⟩
  have bound := law ⟨x,large⟩
  rw [← on_copy] at bound
  exact bound.le.trans (le_add_of_nonneg_right (by unfold inversePower; positivity))

include out hash in
theorem average (B : ∀ t, ∃ N, Nonempty (Realization J reflectionFor ideal u sign k a t N)) :
    Nonempty (AverageCode I f J reflectionFor ideal (explicit d) u sign k a) := by
  choose N b using B
  choose Q q using fun t =>
    compile J reflectionFor ideal u sign k a out hash t (N t) (Classical.choice (b t))
  exact ⟨RowSynthesisFamily.code J reflectionFor ideal u sign k a hash Q
    (fun t => agreement J reflectionFor ideal u sign k a t (N t) (Q t) (q t))⟩

end

end OwfCommit.RecorderConstructionLarge
