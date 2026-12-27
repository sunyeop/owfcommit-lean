import OwfCommit.Extraction.CHV.NativeCHVCompiler
import OwfCommit.Simulation.SimulatorCost

/-! Exact reflections of native Boolean distinguishers. An exact finite
dilation exists for every instrument. Supplied native gate words also
give such a dilation and compile the reflection using a reusable flag. -/
namespace OwfCommit.SenderReflection

open Matrix ClassicalInteraction NativeSenderOpening InstrumentDilation SimulatorCost PublicHashKey
open scoped Classical ComplexOrder Kronecker
noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

set_option allowUnsafeReducibility true in
attribute [local reducible] InstrumentReflection.gates

open private OwfCommit.PublicModel.Protocol from OwfCommit.Binding.Reduction.PublicModel
open private OwfCommit.InstrumentReflection.flag OwfCommit.InstrumentReflection.projector
  from OwfCommit.Recording.Estimates.InstrumentReflection

section Finite

/-- Build the exact finite reflection implementation at every length
using the sender's own Boolean outcome instrument and blank dilation. -/
def finite (J : Interpreter) (P : BitProtocol) (u : J.Program) (n : ℕ) :
    InstrumentReflection.Implementation (J.circuit P u n) :=
  InstrumentReflection.finiteImplementation _

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)

def finiteFor (J : Interpreter) (u : J.Program) : NativeCHVCompiler.Reflection (I := I) (f := f) J u :=
  finite J (OwfCommit.PublicModel.Protocol I f) u

end Finite

section Native

variable {d : ℕ} (I : Instrument Bool d)

local notation "w" => d * workspace I

/-- The phase on actual Kraus records of the selected Boolean outcome. -/
def recordPhase (b : Bool) : Operator w := 1 - (2 : ℂ) • OwfCommit.InstrumentReflection.projector I b

theorem reflection_eq (U : unitaryGroup (Fin w) ℂ) (b : Bool) :
    PhysicalReadout.reflect (InstrumentReflection.gates I U b) = U.valᴴ * recordPhase I b * U.val := by
  let A := OwfCommit.InstrumentReflection.projector I b
  have unit : U.valᴴ * U.val = 1 := Unitary.coe_star_mul_self U
  change 1 - (2 : ℂ) • (U.valᴴ * A * U.val) = U.valᴴ * (1 - (2 : ℂ) • A) * U.val
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,unit]

/-- The initialized compression of the exact reflection is the signed
observable of the native Boolean instrument. -/
theorem reflection_compression (U : unitaryGroup (Fin w) ℂ)
    (initialized : U.val * zeroEmbedding d (blank I) = embed I) (b : Bool) :
    (zeroEmbedding d (blank I))ᴴ * PhysicalReadout.reflect (InstrumentReflection.gates I U b) *
      zeroEmbedding d (blank I) = 1 - (2 : ℂ) • readEffect I b := by
  let L := InstrumentReflection.gates I U b
  have gram : (zeroEmbedding d (blank I))ᴴ * zeroEmbedding d (blank I) = 1 := L.init_iso
  have comp : (zeroEmbedding d (blank I))ᴴ * L.accept * zeroEmbedding d (blank I) = readEffect I b :=
    InstrumentReflection.compression I U initialized b
  change (zeroEmbedding d (blank I))ᴴ * (1 - (2 : ℂ) • L.accept) * zeroEmbedding d (blank I) = _
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,gram,comp]

structure DilationCode (G : GateSet) where
  forward : List (Step G w)
  initialized : run forward * zeroEmbedding d (blank I) = embed I

def wordUnitary {G : GateSet} {q : ℕ} (code : List (Step G q)) : unitaryGroup (Fin q) ℂ :=
  ⟨run code,Matrix.mem_unitaryGroup_iff.mpr (run_unitary code)⟩

def DilationCode.unitary {G : GateSet} (code : DilationCode I G) : unitaryGroup (Fin w) ℂ :=
  wordUnitary code.forward

variable {G : GateSet}

/-- Supply only the original instrument's forward word. Its exact
unitary and initialized columns determine the compiler implementation. -/
def implementation (C : NativeSenderOpening.Circuit)
    (code : ∀ t c, DilationCode (C.distinguish t c) G) : InstrumentReflection.Implementation C where
  implement t c := (code t c).unitary _
  initialized t c := (code t c).initialized

def reflectionFor {size : ℕ → ℕ} {F : NativeTargetHash.Family} (K : Index F) (f : FunctionFamily size)
    (J : Interpreter) (code : ∀ u n t c,
      DilationCode ((J.circuit (OwfCommit.PublicModel.Protocol K f) u n).distinguish t c) G)
    (u : J.Program) : NativeCHVCompiler.Reflection (I := K) (f := f) J u :=
  fun n => implementation _ (code u n)

end Native

section Flag

private def signMatrix {w : ℕ} (p : Fin w → Bool) : Operator w :=
  diagonal fun i => if p i then -1 else 1

private theorem recordPhase_sign {d : ℕ} (I : Instrument Bool d) (b : Bool) :
    recordPhase I b = signMatrix (OwfCommit.InstrumentReflection.flag I b) := by
  ext i j : 1
  by_cases same : i = j
  · subst j
    cases read : OwfCommit.InstrumentReflection.flag I b i <;>
      norm_num [recordPhase,OwfCommit.InstrumentReflection.projector,EdgeDephasing.selectionProjector,signMatrix,read]
  · simp [recordPhase,OwfCommit.InstrumentReflection.projector,EdgeDephasing.selectionProjector,
      signMatrix,Matrix.one_apply_ne same,Matrix.diagonal_apply_ne _ same]

/-- Place the flag in a new bit while preserving every original basis coordinate. -/
def flagColumns {w : ℕ} (p : Fin w → Bool) : RewindCircuit.Rect w (w*2) :=
  fun i j => if i = finProdFinEquiv (j,if p j then (1 : Fin 2) else 0) then 1 else 0

def blankFlag (w : ℕ) : RewindCircuit.Rect w (w*2) := zeroEmbedding w (0 : Fin 2)

theorem extend_blankFlag {w : ℕ} (A : Operator w) :
    RewindCircuit.extend 2 A * blankFlag w = blankFlag w * A := by
  ext i j : 1
  obtain ⟨⟨a,k⟩,rfl⟩ := finProdFinEquiv.surjective i
  rw [show (RewindCircuit.extend 2 A * blankFlag w) (finProdFinEquiv (a,k)) j =
    RewindCircuit.extend 2 A (finProdFinEquiv (a,k)) (finProdFinEquiv (j,0)) by
      simp [Matrix.mul_apply,blankFlag,zeroEmbedding,mul_ite]]
  simp [Matrix.mul_apply,blankFlag,zeroEmbedding,RewindCircuit.extend,Matrix.reindex_apply,
    Matrix.kroneckerMap_apply,Matrix.one_apply,ite_mul,mul_ite]
  by_cases hk : k = 0 <;> simp [hk]

/-- Pad each supplied primitive by the same untouched flag wire. -/
theorem run_lifted {G H : GateSet} {w : ℕ} (lift : Step G w → List (Step H (w*2)))
    (exactLift : ∀ a, run (lift a) = RewindCircuit.extend 2 (step a)) (word : List (Step G w)) :
    run (word.flatMap lift) = RewindCircuit.extend 2 (run word) := by
  induction word with
  | nil => simp [SimulatorCost.run]
  | cons a rest ih =>
    rw [List.flatMap_cons,run_append,ih,exactLift,SimulatorCost.run,RewindCircuit.extend_mul]

/-- The one-wire Z on the borrowed bit. -/
def flagZ (w : ℕ) : Operator (w*2) :=
  diagonal (fun i => if (finProdFinEquiv.symm i).2 = (1 : Fin 2) then -1 else 1)

private theorem flagZ_columns {w : ℕ} (p : Fin w → Bool) :
    flagZ w * flagColumns p = flagColumns p * signMatrix p := by
  unfold flagZ signMatrix
  ext i j : 1
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases selected : i = finProdFinEquiv (j,if p j then (1 : Fin 2) else 0)
  · subst i
    cases h : p j <;> simp [flagColumns,h]
  · simp [flagColumns,selected]

section Word

variable {d : ℕ} {G : GateSet} (I : Instrument Bool d) (U : unitaryGroup (Fin (d*workspace I)) ℂ) (b : Bool)
local notation "w" => d * workspace I

/-- Primitive words on the original workspace plus one flag wire.
The flag definition is fixed by the original instrument's record. -/
structure FlagCode where
  forward : List (Step G (w*2))
  compute : List (Step G (w*2))
  z : Step G (w*2)
  forward_eq : run forward * blankFlag w = blankFlag w * U.val
  compute_eq : run compute * blankFlag w = flagColumns (OwfCommit.InstrumentReflection.flag I b)
  z_eq : step z = flagZ w

/-- Assemble the fixed padded forward word from the original sender's
dilation code and the chosen gate set's primitive lifting operation. -/
def FlagCode.ofDilation {G₀ : GateSet} (code : DilationCode I G₀)
    (lift : Step G₀ w → List (Step G (w*2)))
    (exactLift : ∀ a, run (lift a) = RewindCircuit.extend 2 (step a))
    (compute : List (Step G (w*2))) (z : Step G (w*2))
    (compute_eq : run compute * blankFlag w = flagColumns (OwfCommit.InstrumentReflection.flag I b))
    (z_eq : step z = flagZ w) : FlagCode (G := G) I (code.unitary I) b where
  forward := code.forward.flatMap lift
  compute := compute
  z := z
  forward_eq := by rw [run_lifted lift exactLift,extend_blankFlag]; rfl
  compute_eq := compute_eq
  z_eq := z_eq

variable (F : FlagCode (G := G) I U b)

private theorem run_inverse {q : ℕ} (code : List (Step G q)) : (run code)ᴴ * run code = 1 :=
  Unitary.coe_star_mul_self (wordUnitary code)

private theorem undo_forward : (run F.forward)ᴴ * blankFlag w = blankFlag w * U.valᴴ := by
  have unit : U.val * U.valᴴ = 1 := Unitary.coe_mul_star_self U
  calc
    _ = ((run F.forward)ᴴ * blankFlag w) * (U.val * U.valᴴ) := by rw [unit,Matrix.mul_one]
    _ = ((run F.forward)ᴴ * (blankFlag w * U.val)) * U.valᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [← F.forward_eq,← Matrix.mul_assoc (run F.forward)ᴴ,run_inverse,Matrix.one_mul]

private theorem return_flag :
    (run F.compute)ᴴ * (flagZ w * (run F.compute * blankFlag w)) = blankFlag w * recordPhase I b := by
  let p := OwfCommit.InstrumentReflection.flag I b
  have z : flagZ w * flagColumns p = flagColumns p * recordPhase I b :=
    (flagZ_columns p).trans (congrArg (flagColumns p * ·) (recordPhase_sign I b).symm)
  calc
    _ = (run F.compute)ᴴ * ((run F.compute * blankFlag w) * recordPhase I b) := by rw [F.compute_eq,z]
    _ = ((run F.compute)ᴴ * run F.compute) * (blankFlag w * recordPhase I b) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [run_inverse,Matrix.one_mul]

def FlagCode.word : List (Step G (w*2)) :=
  F.forward ++ F.compute ++ [F.z] ++ backward F.compute ++ backward F.forward

/-- Compute the actual outcome flag, apply Z, and uncompute both the
flag and the native dilation. The ancillary bit returns to blank. -/
theorem FlagCode.denotes : run F.word * blankFlag w =
    blankFlag w * PhysicalReadout.reflect (InstrumentReflection.gates I U b) := by
  rw [reflection_eq]
  simp only [FlagCode.word,run_append,run_backward,SimulatorCost.run,Matrix.one_mul,F.z_eq]
  calc
    _ = ((run F.forward)ᴴ * ((run F.compute)ᴴ * (flagZ w * (run F.compute * blankFlag w)))) * U.val := by
      simp only [Matrix.mul_assoc,F.forward_eq]
    _ = _ := by
      rw [return_flag I U b F,← Matrix.mul_assoc (run F.forward)ᴴ,undo_forward I U b F]
      simp only [Matrix.mul_assoc]

theorem FlagCode.length : F.word.length = 2 * F.forward.length + 2 * F.compute.length + 1 := by
  simp only [FlagCode.word,List.length_append,List.length_cons,List.length_nil,backward,List.length_map,List.length_reverse]
  omega

end Word
end Flag
end
end OwfCommit.SenderReflection
