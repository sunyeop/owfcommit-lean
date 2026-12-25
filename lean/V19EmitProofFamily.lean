import V19EmitProofRows
import V19PropagateProofCode
import V19TapeProofClosure

/-! Original selector tape and fixed-depth strategy with finite probes.
The entire probe loss is bounded pointwise by half the error allowance. -/
namespace OwfCommit.V19EmitProofFamily
open V19PropagateProof V19TapeProofClosure V19UniformInverter

open Filter NativeSenderOpening V19NativeCHVCompiler V19PublicKey V19CHVJointOracle
open V19InverterTapeTheorem V19InverterValidExecution V19PooledInverterSynthesis
open scoped Classical

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
attribute [local irreducible] V19Grid.schedule V19CHVIdealBound.LowerBound V19InverterTapeTheorem.family

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}

variable (J : Interpreter) (reflectionFor : ∀ u : J.Program, Reflection (I := I) (f := f) J u)
  (ideal : ∃ (cfg : V19CHVDiscreteCut.Parameters) (δ : ℝ), 0 < δ ∧
    V19CHVIdealBound.LowerBound (I := I) (f := f) cfg δ)
  (u : J.Program) (sign : Bool) (k a : ℕ)

local notation "S" => V19InverterTapeTheorem.family J reflectionFor ideal u sign k a
local notation "cfg₀" => (V19CHVIdealBound.calibration ideal).cfg

variable (t n : ℕ) (h : (V19Grid.schedule I.wire f).normal n = true)
local notation "X" => ((S).measured.input n h).native
local notation "R" => precision (V19SourceExtraction.pivots n (d n)) n t

def rows : FamilyRows J reflectionFor ideal u sign k a h := fun c j =>
  V19EmitProofRows.rows X c j cfg₀ R (precision_pos _ _ _)

local notation "B" => rows J reflectionFor ideal u sign k a t n h

theorem close : familyNear J reflectionFor ideal u sign k a h B (4*(R:ℝ)⁻¹) :=
  fun c j => V19EmitProofRows.near X c j cfg₀ R (precision_pos _ _ _)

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
    (agreement : ∀ t, ∀ᶠ n in atTop, ∃ h : (V19Grid.schedule I.wire f).normal n = true,
      validScore I f n (read J reflectionFor ideal u sign k a t n h) ≤
        validScore I f n (fun y tape => (machine t).execute n (tapeInput n y tape)) +
          inversePower n t / 2) :
    AverageCode I f J reflectionFor ideal (explicit d) u sign k a :=
  averageCodeOfRows J reflectionFor ideal u sign k a (explicit d)
    (fun t => ⟨machine t,V19TapeProofWidth.selector_small I f hash⟩)
    (rows J reflectionFor ideal u sign k a) (close J reflectionFor ideal u sign k a) agreement

end
end OwfCommit.V19EmitProofFamily
