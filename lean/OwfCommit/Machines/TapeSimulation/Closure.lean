import OwfCommit.Machines.TapeSimulation.Sampling

/-! An auxiliary probability model for the exact logical mixture.
Its extra laws need not be computable. The security theorem below is
derived under the original machine assumption by comparison with one
actual finite instruction table per law. -/
namespace OwfCommit.TapeSimulationClosure

open Filter FairTapeMachine PooledInverterSynthesis
open UniformInverter TapeSimulationWidth TapeSimulationSampling
open InverterValidExecution PublicHashKey NativeSenderOpening NativeCHVCompiler
open scoped Classical ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable (d : ℕ → ℕ)

structure Short (w : ℕ → ℕ) where
  quantum : QuantumCode (fun n => d n + w n)
  small : Small w

def envelope : ComputationModel d where
  ClassicalP := (original backend d).ClassicalP
  eval := (original backend d).eval
  UniformQPT := (original backend d).UniformQPT ⊕ (Σ w, Short d w)
  run
    | .inl p => Code.run p
    | .inr ⟨_,Q⟩ => logical Q.quantum

def explicit (w : ℕ → ℕ) : ComputationModel (fun n => d n + w n) where
  ClassicalP := ClassicalCode _
  eval := ClassicalCode.eval
  UniformQPT := Short d w
  run Q := Q.quantum.execute

def fair : FairInput (envelope d) (explicit d) where
  sample w _ Q := .inr ⟨w,Q⟩
  run_sample w _ Q n y := by
    change logical Q.quantum n y = _
    rw [logical]
    apply congrArg (PMF.bind _)
    funext t
    rw [append_eq]
    rfl

variable {d}

theorem security {f : FunctionFamily d} (hf : IsPostQuantumOWF (original backend d) f) :
    IsPostQuantumOWF (envelope d) f where
  outputLength := hf.outputLength
  computable := hf.computable
  oneWay := by
    rintro (p | ⟨w,Q⟩)
    · exact hf.oneWay p
    · exact secure Q.quantum hf Q.small

/-- The original target reduction is unchanged, including both classical
stages. Its output goes into the unmodified summand of the envelope. -/
def includeTarget {f : FunctionFamily d} {H : NativeTargetHash.Family}
    (T : NativeTargetHash.ClassicalTargetReduction H (original backend d) f) :
    NativeTargetHash.ClassicalTargetReduction H (envelope d) f where
  Attack := T.Attack
  first := T.first
  second := T.second
  simulate := T.simulate
  simulate_first := T.simulate_first
  simulate_second := T.simulate_second
  invert A k h := by
    obtain ⟨p,j,large⟩ := T.invert A k h
    exact ⟨.inl p,j,large⟩

variable {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {J : Interpreter} {reflectionFor : ∀ u : J.Program, Reflection (I := I) (f := f) J u}
  {ideal : ∃ (cfg : CHVDiscreteCut.Parameters) (δ : ℝ), 0 < δ ∧
    CHVIdealBound.LowerBound (I := I) (f := f) cfg δ}
  {u : J.Program} {sign : Bool} {k a : ℕ}

def localCompilation (hash : Polynomial F.input)
    (S : Certificate I f J reflectionFor ideal u sign k a) :
    InverterGateError.LocalCompilation I f J reflectionFor ideal
      (explicit d) u sign k a where
  code t := ⟨S.programs.quantum t,selector_small I f hash⟩
  workspace := S.toRaw.workspace
  copy := S.toRaw.copy
  idealCopy := S.toRaw.idealCopy
  localBudget := S.toRaw.localBudget
  actualCopy := S.programs.actualCopy

def average (hash : Polynomial F.input) (S : Certificate I f J reflectionFor ideal u sign k a) :
    AverageCode I f J reflectionFor ideal (explicit d) u sign k a :=
  (localCompilation hash S).toCopy.averageCode

end

end OwfCommit.TapeSimulationClosure
