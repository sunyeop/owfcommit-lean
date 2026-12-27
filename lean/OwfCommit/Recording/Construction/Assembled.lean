import OwfCommit.Recording.Construction.Code
import OwfCommit.Recording.ResponseSampler.Seal

/-! Convert a finite family of uniform adaptive plans, with all randomness internal to the plans, into the required average implementation. -/
namespace OwfCommit.RecorderConstructionAssembled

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

local notation "obs" => reported J reflectionFor ideal u sign k a

structure Realization (t : ℕ) where
  p : X → ℕ
  w : X → ℕ
  time : X → ℕ
  run : ∀ x : X, Plan (Option (Bits x.n)) (2^p x) (w x)
  memory : Computes sec word (digits p)
  width : Computes sec word (digits w)
  clock : Computes sec word (digits time)
  bounded : ∀ x, Bounded (run x) (time x)
  uniform : Serves sec word run time (fun _ => MeasuredProgramSpec.record)
  exactScore : ∀ x, success (f x.n) x.y (obs t x) =
    score (fun _ : Bits 0 => run x) (time x) (accepts (f x.n) x.y)

variable (out : Polynomial d) (hash : Polynomial F.input)
include out hash

theorem generated (t : ℕ) (B : Realization J reflectionFor ideal u sign k a t) :
    Generated J reflectionFor ideal u sign k a t := by
  obtain ⟨fit,N,_⟩ := inputs I f out hash
  let T : Family B.p B.w (fun _ => 0) sec := fun x _ => B.run x
  refine ⟨B.p,B.w,fun _ => 0,B.time,fun x _ => closedPlan (B.run x) (B.time x),?_,?_⟩
  · exact ResponseSamplerSeal.spec (P := T) fit N B.memory B.width B.clock
      (number fit 0) N (fun x _ => B.bounded x) (fun _ _ access _ => B.uniform.pull access)
  · intro x
    rw [B.exactScore]
    unfold score
    simp only [ResponseSamplerSeal.law (B.run x) (B.time x) (B.time x) [] (by simp)]
    exact le_add_of_nonneg_right (by unfold inversePower; positivity)

theorem average (B : ∀ t, Nonempty (Realization J reflectionFor ideal u sign k a t)) :
    Nonempty (AverageCode I f J reflectionFor ideal (explicit d) u sign k a) :=
  RecorderConstructionCode.code J reflectionFor ideal u sign k a out hash
    (fun t => generated J reflectionFor ideal u sign k a out hash t (Classical.choice (B t)))

end

end OwfCommit.RecorderConstructionAssembled
