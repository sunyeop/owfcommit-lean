import OwfCommit.Extraction.CHV.NativeInversion
import OwfCommit.Extraction.CHV.QueryStrategy
import OwfCommit.Extraction.CHV.MeasuredCHVFamily
import OwfCommit.Model.PhysicalSender

/-! Public compilation with the original native CHV terminal oracle.
The external extraction estimate concerns only the original observed
pair at the end of the supplied CHV prefix. The witness substitution,
fingerprint bound and inversion transfer are native conclusions. -/
namespace OwfCommit.NativeCHVCompiler

open NativeSenderOpening ProverInstruments PublicHashKey OperationalPooledCHV
open scoped Classical ENNReal
noncomputable section

open private OwfCommit.PublicModel.Protocol from OwfCommit.Binding.Reduction.PublicModel

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {M : ComputationModel d} {B : SenderSemantics} {sign : Bool}
  {n k a b : ℕ} {C : ℕ → ℕ+}
  {normal : (ProtocolGrid.schedule I.wire f).normal n = true}

private abbrev Component (n : ℕ) := Fin ((ProtocolGrid.schedule I.wire f).componentsPred n + 1)
private abbrev Repetition (n : ℕ) := Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred n + 1)

/-- One actual selected-source oracle with its external pre-output
strategy and its quantitative original observed-success premise. -/
structure Endpoint (X : Native I f n normal sign k b) (constant : ℕ+) (ε : ℝ)
    (c : Component (I := I) (f := f) n) (j : Repetition (I := I) (f := f) n) where
  contexts : ℕ
  context : PMF (Fin contexts)
  rewind : CHVQueryStrategy.StoppedQueries X c j context
  success : CHVQueryStrategy.Success X c j context rewind constant ε

namespace Endpoint
variable {X : Native I f n normal sign k b} {constant : ℕ+} {ε : ℝ}
  {c : Component (I := I) (f := f) n} {j : Repetition (I := I) (f := f) n}
  (P : Endpoint X constant ε c j)

/-- Resume the true honest sender at the stopping position chosen by
the external rewind/record strategy. -/
abbrev queries := CHVQueryStrategy.queries X c j P.context P.rewind

/-- The challenge readout runs the verified native witness experiment. -/
def read : Bits (d n) → PMF (Option (Bits n)) :=
  CHVNativeInversion.read X c j P.context P.queries

theorem lower (positive : 0 < ε) (reached : ε < X.recorder.pair c j) :
    ε^2 / HeavyPooledCHV.denominator (d := d) n constant -
      HeavyPooledCHV.fingerprintLoss b ≤
    (HeavyPooledInversion.experiment (f n) P.read true).toReal :=
  CHVNativeInversion.lower X c j P.context P.queries constant ε positive reached
    ((CHVQueryStrategy.success_iff X c j P.context P.rewind constant ε).mp P.success)

end Endpoint

/-- Both the public extraction threshold and the fingerprint width are
shared by all component copies at one length. -/
structure Family (I : Index F) (f : FunctionFamily d) (sign : Bool) (k a : ℕ) (C : ℕ → ℕ+) where
  sender : ∀ n h, RootScheduledSetup.Parameters I f n h sign k
  endpoint : ∀ n h (c : Component (I := I) (f := f) n) (j : Repetition (I := I) (f := f) n),
    let b := MeasuredCHVFamily.width d a C n
    Endpoint (((sender n h).setup b).input b).native (C n) (inversePower n a / 2) c j

namespace Family

variable (S : Family I f sign k a C)

def measured : MeasuredCHVFamily.Family I f sign k a C where
  sender := S.sender
  readAt := fun n h c j => (S.endpoint n h c j).read
  lower := fun n h c j reached => (S.endpoint n h c j).lower (by unfold inversePower; positivity) reached

abbrev pooled := S.measured.pooled

end Family

/-- The uniform implementation runs the very measured native mixture.
Registration and opening semantics are inherited from the same sender. -/
abbrev Programs (S : Family I f sign k a C) (p : B.Attack) :=
  MeasuredCHVFamily.Programs S.measured (M := M) p

def Programs.ofInterpreter (S : Family I f sign k a C) (interp : Interpreter)
    (efficient : BitProtocol → Prop) (live : BitProtocol → ℕ → Transcript → Bool) (p : interp.Program)
    (inverter : ApproximateInverter.Implementation M S.pooled) (attack : F.Attack)
    (registration : UniformCollisionBackend.Registration F attack S.measured.collision)
    (stopping : ∀ n, live (OwfCommit.PublicModel.Protocol I f) n = (ExchangeGrammar.rule I.wire f).valid n)
    (sender : ∀ᶠ n in Filter.atTop, ∀ h,
      (S.sender n h).circuit = interp.circuit (OwfCommit.PublicModel.Protocol I f) p n) :
    Programs S (M := M) (B := interp.semantics efficient live) p :=
  MeasuredCHVFamily.Programs.ofInterpreter S.measured interp efficient live p inverter attack
    registration stopping sender

structure Backend (I : Index F) (f : FunctionFamily d) (M : ComputationModel d) (B : SenderSemantics) where
  estimates : FiniteGateCompiler.Estimates
  honest : B.uniformClassicalP (OwfCommit.PublicModel.Protocol I f)
  hash : NativeTargetHash.ClassicalTargetReduction F M f
  width : ∃ c l : ℕ, ∀ n, F.input n ≤ c*(n+1)^l
  constant : ℕ → ℕ+
  growth : ∃ c l : ℕ, ∀ᶠ n in Filter.atTop, (constant n : ℕ) ≤ c*(n+1)^l
  compile : ∀ (p : B.Attack) (sign : Bool) (k a : ℕ),
    ∃ S : Family I f sign k a constant, Nonempty (Programs S (M := M) p)

def Backend.measured (K : Backend I f M B) : MeasuredCHVFamily.Backend I f M B where
  estimates := K.estimates
  honest := K.honest
  hash := K.hash
  width := K.width
  constant := K.constant
  growth := K.growth
  compile p sign k a := by
    obtain ⟨S,P⟩ := K.compile p sign k a
    exact ⟨S.measured,P⟩

section Interpreter

variable (J : Interpreter)

abbrev Reflection (p : J.Program) :=
  ∀ n, InstrumentReflection.Implementation (J.circuit (OwfCommit.PublicModel.Protocol I f) p n)

/-- The canonical scheduled sender runs the original interpreter's
circuit at this length with its supplied reflection implementation. -/
def interpreterSender (p : J.Program) (sign : Bool) (k : ℕ) (reflection : Reflection (I := I) (f := f) J p)
    (n : ℕ) (h : (ProtocolGrid.schedule I.wire f).normal n = true) :
    RootScheduledSetup.Parameters I f n h sign k :=
  PhysicalSender.parameters I f n h sign k (J.circuit (OwfCommit.PublicModel.Protocol I f) p n)
    (reflection n)

abbrev InterpreterEndpoints (p : J.Program) (sign : Bool) (k a : ℕ) (constant : ℕ+)
    (reflection : Reflection (I := I) (f := f) J p) :=
  ∀ n h (c : Component (I := I) (f := f) n) (j : Repetition (I := I) (f := f) n),
    let b := MeasuredCHVFamily.width d a (fun _ => constant) n
    Endpoint (((interpreterSender J p sign k reflection n h).setup b).input b).native
      constant (inversePower n a / 2) c j

def interpreterFamily (p : J.Program) (sign : Bool) (k a : ℕ) (constant : ℕ+)
    (reflection : Reflection (I := I) (f := f) J p)
    (endpoints : InterpreterEndpoints J p sign k a constant reflection) :
    Family I f sign k a (fun _ => constant) where
  sender := interpreterSender J p sign k reflection
  endpoint := endpoints

variable {J} {p : J.Program} {constant : ℕ+}
  {reflection : Reflection (I := I) (f := f) J p}

structure InterpreterPrograms (endpoints : InterpreterEndpoints J p sign k a constant reflection) where
  inverter : ApproximateInverter.Implementation M (interpreterFamily J p sign k a constant reflection endpoints).pooled
  attack : F.Attack
  registration : UniformCollisionBackend.Registration F attack
    (interpreterFamily J p sign k a constant reflection endpoints).measured.collision

variable (J) (efficient : BitProtocol → Prop) (live : BitProtocol → ℕ → Transcript → Bool)

/-- The sender is fixed by the interpreter. The uniform backend supplies
the native extraction and collision programs, with one absolute CHV constant. -/
structure InterpreterBackend (I : Index F) (f : FunctionFamily d) (M : ComputationModel d) where
  estimates : FiniteGateCompiler.Estimates
  honest : efficient (OwfCommit.PublicModel.Protocol I f)
  stopping : ∀ n, live (OwfCommit.PublicModel.Protocol I f) n = (ExchangeGrammar.rule I.wire f).valid n
  hash : NativeTargetHash.ClassicalTargetReduction F M f
  width : ∃ c l : ℕ, ∀ n, F.input n ≤ c*(n+1)^l
  constant : ℕ+
  reflection : ∀ p, Reflection (I := I) (f := f) J p
  compile : ∀ (p : J.Program) (sign : Bool) (k a : ℕ),
    ∃ endpoints : InterpreterEndpoints J p sign k a constant (reflection p),
      Nonempty (InterpreterPrograms (M := M) endpoints)

variable {J efficient live}

/-- Obtain opening agreement from the interpreter definition itself at
every length and use the same absolute constant for all attacks. -/
def InterpreterBackend.interpreterBackend (K : InterpreterBackend J efficient live I f M) :
    Backend I f M (J.semantics efficient live) where
  estimates := K.estimates
  honest := K.honest
  hash := K.hash
  width := K.width
  constant := fun _ => K.constant
  growth := ⟨K.constant,0,Filter.Eventually.of_forall fun _ => by simp⟩
  compile p sign k a := by
    obtain ⟨endpoints,⟨P⟩⟩ := K.compile p sign k a
    let S := interpreterFamily J p sign k a K.constant (K.reflection p) endpoints
    exact ⟨S,⟨Programs.ofInterpreter S J efficient live p P.inverter P.attack P.registration K.stopping
      (Filter.Eventually.of_forall fun _ _ => rfl)⟩⟩

end Interpreter

theorem commitment (hf : IsPostQuantumOWF M f) (K : Backend I f M B) :
    B.uniformClassicalP (OwfCommit.PublicModel.Protocol I f) ∧
      PerfectlyCorrect (OwfCommit.PublicModel.Protocol I f) ∧
      StatisticallyHiding B.execution (OwfCommit.PublicModel.Protocol I f) ∧
      CollapseBinding B.execution (OwfCommit.PublicModel.Protocol I f) :=
  MeasuredCHVFamily.commitment hf K.measured

theorem commitment_of_construction (M : ComputationModel d) (B : SenderSemantics)
    (build : ∀ f : FunctionFamily d, (∃ p : M.ClassicalP, M.eval p = f) →
      (∃ c k : ℕ, ∀ n, d n ≤ c*(n+1)^k) →
      ∃ (F : NativeTargetHash.Family) (I : Index F), Nonempty (Backend I f M B)) :
    MainClaim M B.execution := by
  intro f hf
  obtain ⟨_,I,⟨K⟩⟩ := build f hf.computable hf.outputLength
  exact ⟨OwfCommit.PublicModel.Protocol I f,commitment hf K⟩

open ArgumentReduction ArgumentTheorem VerifiedSimulation in
theorem argument {K R} (D : WitnessPreservingReduction K R) (hf : IsPostQuantumOWF M f) (S : Backend I f M B)
    (U : ProverInstruments.Family R) (C : CircuitSoundness.Compilation D U B.execution (OwfCommit.PublicModel.Protocol I f))
    (N : NativePrograms) {G : SimulatorCost.GateSet} (backend : GuessCircuitCost.Backend N G (OwfCommit.PublicModel.Protocol I f))
    {H : HonestClocks} (honest : HonestAccounting D (OwfCommit.PublicModel.Protocol I f) H) :
    CertifiedArgument.Conclusion D U B.execution H (OwfCommit.PublicModel.Protocol I f) N backend.faithfulDilation
      (SourceSimulator.registerClock D backend.clock).time :=
  MeasuredCHVFamily.argument D hf S.measured U C N backend honest

end
end OwfCommit.NativeCHVCompiler
