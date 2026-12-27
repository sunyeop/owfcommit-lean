import OwfCommit.Circuits.RowSynthesis.Family
import OwfCommit.Circuits.MeasuredPrograms.Code
import OwfCommit.OneWayness.Normalization.Input
import OwfCommit.Circuits.Gates.SelectorWidthCode

/-! Read the public selector and the image from the same input word for every genuine copy. The machine receives no auxiliary length or promise bits. -/
namespace OwfCommit.RecorderConstructionInput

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
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
attribute [local irreducible] ProtocolGrid.schedule CHVIdealBound.LowerBound InverterTapeTheorem.family

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}

variable (I : Index F) (f : FunctionFamily d)

structure Case where
  n : ℕ
  normal : (ProtocolGrid.schedule I.wire f).normal n = true
  y : Bits (d n)
  slot : Copy I f n

abbrev length (n : ℕ) := d n + width I f n

theorem length_poly (out : Polynomial d) (hash : Polynomial F.input) :
    Polynomial (length I f) :=
  (show Poly id d from out).add (width_polynomial I f hash)

variable {I f}

def tape (x : Case I f) := encode I f x.n x.slot

def raw (x : Case I f) : Bits (length I f x.n) := tapeInput x.n x.y (tape x)

def input (x : Case I f) : Word := inputWord x.n (raw x)

variable (I f)

local notation "X" => Case I f
local notation "sec" => @Case.n _ _ I f
local notation "word" => @input _ _ I f

theorem inputs (out : Polynomial d) (hash : Polynomial F.input) :
    Fits sec word ∧ Computes sec word (digits sec) ∧
      Computes sec word (fun x => List.ofFn (raw x)) := by
  let t : X → NormalizationInput.Input (length I f) := fun x => ⟨x.n, raw x⟩
  obtain ⟨room,a,b⟩ := NormalizationInput.inputs (length_poly I f out hash)
  exact ⟨Poly.restrict room t,a.restrict t,b.restrict t⟩

theorem fields (out : Polynomial d) (hash : Polynomial F.input)
    (root : FairTapeMachine.WidthCode F.width) :
    Computes sec word (fun x => List.ofFn x.y) ∧
    Computes sec word (fun x => List.ofFn (tape x)) := by
  obtain ⟨room,N,V⟩ := inputs I f out hash
  have B := WordAlgorithmWidth.invoke (SelectorWidthCode.compileOfInputBound I f root hash) room N
  have parts := NormalizationInput.pieces (a := fun x => d x.n) (v := @raw _ _ I f) room B V
  simpa only [raw,tapeInput,Equiv.apply_symm_apply] using parts

end

end OwfCommit.RecorderConstructionInput
