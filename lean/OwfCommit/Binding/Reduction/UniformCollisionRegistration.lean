import OwfCommit.Binding.Reduction.UniformCollisionBackend
import OwfCommit.Extraction.CHV.MeasuredCHVFamily
import OwfCommit.Model.PhysicalSender

/-! Exact registration for the program interpreter of the two-stage hash
game. The retained classical label and quantum register cross the key cut
together. -/
namespace OwfCommit.UniformCollisionRegistration

open ProverInstruments UniformCollisionBackend
open scoped ENNReal
noncomputable section

variable {F : NativeTargetHash.Family} {Code : Type} (compile : Code → Attack F)

/-- The typed interpretation preserves the registers and the two pieces
of code, and only changes the outer hash attack language. -/
def retag {n : ℕ} (L : Length F n) : Length (typedHash F compile) n where
  dim := L.dim
  initial := L.initial
  Label := L.Label
  start := L.start
  respond := L.respond

@[simp] theorem retag_game {n : ℕ} (L : Length F n) :
    programGame (retag compile L) = programGame L := rfl

/-- Register the actual instructions run by one fixed code at all lengths.
The storing operation transfers the state without cloning or measuring it. -/
def register (id : Code) : Registration (typedHash F compile) id
    (fun n => retag compile (compile id n)) where
  store _ label state := (label,state)
  first _ := rfl
  second n key shift p _ _ := by
    change F.Key n at key
    change Bits (F.input n) at shift
    change (Bits (F.width n) × (compile id n).Label) × State (compile id n).dim at p
    change ((((compile id n).respond (key,shift)
      (NativeTargetHash.pack (NativeTargetHash.pack.symm p.1.1)) p.1.2).run p.2).map
      (fun x => x.1.map NativeTargetHash.pack.symm)) = _
    rw [Equiv.apply_symm_apply]
    rfl

/-- Code identity is enough to register a compiled family in the typed
interpreter. Both wire laws follow from its implementation. -/
def registerCompiled (id : Code) (program : Attack F) (same : ∀ n, compile id n = program n) :
    Registration (typedHash F compile) id (fun n => retag compile (program n)) :=
  (funext same) ▸ register compile id

theorem compiled_game (id : Code) (program : Attack F) (same : ∀ n, compile id n = program n) (n : ℕ) :
    (typedHash F compile).targetHashGame.experiment id n = programGame (program n) :=
  ((registerCompiled compile id program same).experiment n).trans (retag_game compile (program n))

section Sender

open NativeSenderOpening PublicHashKey

open private OwfCommit.FiniteGateCompiler.normal OwfCommit.FiniteGateCompiler.exponent
  from OwfCommit.Circuits.Gates.FiniteGateCompiler
open private OwfCommit.PublicModel.collision_negligible from OwfCommit.Binding.Reduction.PublicModel

theorem negligible {M : ComputationModel d} {f : FunctionFamily d}
    (hf : IsPostQuantumOWF M f)
    (T : NativeTargetHash.ClassicalTargetReduction (typedHash F compile) M f) (code : Code) :
    Negligible (fun n => programGame (compile code n) true) := by
  have eq : (fun n => programGame (compile code n) true) =
      fun n => (typedHash F compile).targetHashGame.experiment code n true := by
    funext n
    rw [experiment_run]
  rw [eq]
  exact OwfCommit.PublicModel.collision_negligible hf T code

variable {d : ℕ → ℕ} (I : Index F) (f : FunctionFamily d)

private abbrev calendar := ProtocolGrid.schedule I.wire f

/-- Collision compilation reads only the recorder setup. In particular, its
two stages can be generated before selecting any CHV endpoints. -/
def fromSender (sign : Bool) (k a : ℕ) (C : ℕ → ℕ+)
    (sender : ∀ n h, RootScheduledSetup.Parameters I f n h sign k) : Attack F :=
  let normal := OwfCommit.FiniteGateCompiler.normal (I := I) (f := f)
  let input := fun n h =>
    let b := MeasuredCHVFamily.width d a C n
    ((sender n (normal n h)).setup b).input b
  UniformCollisionPublic.heavyFamily normal
    (fun n h => (input n h).native.recorder)
    (fun n => OwfCommit.FiniteGateCompiler.exponent (I := I) (f := f) n k)
    (fun n h => ((input n h).native.scheduled).1)

theorem fromSender_eq {sign : Bool} {k a : ℕ} {C : ℕ → ℕ+}
    (S : MeasuredCHVFamily.Family I f sign k a C) :
    fromSender I f sign k a C S.sender = S.collision := rfl

structure Request (J : Interpreter) where
  sender : J.Program
  orientation : Bool
  bindingExponent : ℕ
  extractionExponent : ℕ

variable (J : Interpreter)
  (reflection : ∀ p n,
    InstrumentReflection.Implementation (J.circuit (PublicTheorem.protocol I.wire f) p n))

/-- The actual closed collision instructions for the sender's reflected
interpreter circuit. The public accuracy parameters are held by the code. -/
def compileRequest (C : ℕ+) (code : Request J) : Attack F :=
  fromSender I f code.orientation code.bindingExponent code.extractionExponent (fun _ => C)
    (fun n h => PhysicalSender.parameters I f n h code.orientation code.bindingExponent
      (J.circuit (PublicTheorem.protocol I.wire f) code.sender n) (reflection code.sender n))

theorem compileRequest_eq (C : ℕ+) (code : Request J)
    (S : MeasuredCHVFamily.Family I f code.orientation code.bindingExponent code.extractionExponent
      (fun _ => C))
    (same : ∀ n (h : (calendar I f).normal n = true),
      S.sender n h = PhysicalSender.parameters I f n h code.orientation code.bindingExponent
        (J.circuit (PublicTheorem.protocol I.wire f) code.sender n) (reflection code.sender n)) :
    compileRequest I f J reflection C code = S.collision := by
  rw [← fromSender_eq, compileRequest, funext (fun n => funext (same n))]

/-- The hash itself is unchanged when its original attack language is
equipped with the typed program interpreter. -/
def interpreterHash (C : ℕ+) : NativeTargetHash.Family :=
  typedHash F (compileRequest I f J reflection C)

end Sender

section BaseGame

variable {d : ℕ → ℕ} {M : ComputationModel d} {f : FunctionFamily d} (F : NativeTargetHash.Family)

/-- The external base-hash reduction only needs to invert attacks in the
image of the verified uniform-target, random-block transformation. -/
def ofBaseInversion (invert : ∀ (A : F.Attack) (k : ℕ),
    (∃ᶠ (n : ℕ) in Filter.atTop, (↑(n + 1) : ℝ≥0∞)⁻¹ ^ k ≤
      F.baseExperiment n (PMF.uniformOfFintype (Bits (F.input n))) (F.baseResponse A n) true) →
    ∃ (U : M.UniformQPT) (j : ℕ), ∃ᶠ n in Filter.atTop,
      (↑(n + 1 : ℕ) : ℝ≥0∞)⁻¹ ^ j ≤ inversionProbability f (M.run U) n) :
    NativeTargetHash.ClassicalTargetReduction F M f where
  Attack := F.Attack
  first _ n := PMF.uniformOfFintype (Bits (F.input n))
  second := F.baseResponse
  simulate := id
  simulate_first _ _ := rfl
  simulate_second _ _ := rfl
  invert := invert

end BaseGame
end
end OwfCommit.UniformCollisionRegistration
