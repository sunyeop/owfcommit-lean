import OwfCommit.Circuits.RowSynthesis.Rows
import OwfCommit.Circuits.EffectBounds.Code
import OwfCommit.Machines.TapeSimulation.Closure

/-! Original selector tape and fixed-depth strategy with finite probes.
The entire probe loss is bounded pointwise by half the error allowance. -/
namespace OwfCommit.RowSynthesisFamily
open EffectBound TapeSimulationClosure UniformInverter

open Filter NativeSenderOpening NativeCHVCompiler PublicHashKey CHVJointOracle
open InverterTapeTheorem InverterValidExecution PooledInverterSynthesis
open scoped Classical

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
attribute [local irreducible] ProtocolGrid.schedule CHVIdealBound.LowerBound InverterTapeTheorem.family

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}

variable (J : Interpreter) (reflectionFor : ∀ u : J.Program, Reflection (I := I) (f := f) J u)
  (ideal : ∃ (cfg : CHVDiscreteCut.Parameters) (δ : ℝ), 0 < δ ∧
    CHVIdealBound.LowerBound (I := I) (f := f) cfg δ)
  (u : J.Program) (sign : Bool) (k a : ℕ)

local notation "S" => InverterTapeTheorem.family J reflectionFor ideal u sign k a
local notation "cfg₀" => (CHVIdealBound.calibration ideal).cfg

variable (t n : ℕ) (h : (ProtocolGrid.schedule I.wire f).normal n = true)
local notation "X" => ((S).measured.input n h).native
local notation "R" => precision (TreeSourceExtraction.pivots n (d n)) n t

def rows : FamilyRows J reflectionFor ideal u sign k a h := fun c j =>
  RowSynthesisRows.rows X c j cfg₀ R (precision_pos _ _ _)

local notation "B" => rows J reflectionFor ideal u sign k a t n h

theorem close : familyNear J reflectionFor ideal u sign k a h B (4*(R:ℝ)⁻¹) :=
  fun c j => RowSynthesisRows.near X c j cfg₀ R (precision_pos _ _ _)

def read := rowRun J reflectionFor ideal u sign k a h B

theorem pointwise (y : Bits (d n)) (tape : Tape I f n) :
    success (f n) y (nativeRun I f S n y tape) ≤
      success (f n) y (read J reflectionFor ideal u sign k a t n h y tape) + inversePower n t / 2 :=
  tape_precision J reflectionFor ideal u sign k a h B t
    (close J reflectionFor ideal u sign k a t n h) y tape

theorem average :
    validScore I f n (nativeRun I f S n) ≤
      validScore I f n (read J reflectionFor ideal u sign k a t n h) + inversePower n t / 2 :=
  average_precision J reflectionFor ideal u sign k a h B t
    (close J reflectionFor ideal u sign k a t n h)

def code (hash : Polynomial F.input)
    (machine : ℕ → QuantumCode (fun n => d n + width I f n))
    (agreement : ∀ t, ∀ᶠ n in atTop, ∃ h : (ProtocolGrid.schedule I.wire f).normal n = true,
      validScore I f n (read J reflectionFor ideal u sign k a t n h) ≤
        validScore I f n (fun y tape => (machine t).execute n (tapeInput n y tape)) +
          inversePower n t / 2) :
    AverageCode I f J reflectionFor ideal (explicit d) u sign k a :=
  averageCodeOfRows J reflectionFor ideal u sign k a (explicit d)
    (fun t => ⟨machine t,TapeSimulationWidth.selector_small I f hash⟩)
    (rows J reflectionFor ideal u sign k a) (close J reflectionFor ideal u sign k a) agreement

end
end OwfCommit.RowSynthesisFamily
