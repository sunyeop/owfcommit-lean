import OwfCommit.Extraction.CHV.PhysicalFamily
import OwfCommit.Model.PhysicalSender
import OwfCommit.Extraction.CHV.FixedCHVCompiler

/-! Public security for the native circuit interpreter. The source input,
original pair score and decoded witness law refer to the same CHV execution.
The model supplies the external extraction theorem and uniform gate programs. -/
namespace OwfCommit.PhysicalCHVCompiler

open NativeSenderOpening PublicHashKey ApproximateInverter Filter
open scoped Classical ENNReal
noncomputable section
open private OwfCommit.PublicModel.Protocol from OwfCommit.Binding.Reduction.PublicModel

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {M : ComputationModel d} (J : Interpreter)
private abbrev grid := ProtocolGrid.schedule I.wire f
private abbrev protocol := OwfCommit.PublicModel.Protocol I f
variable (p : J.Program) (sign : Bool) (k a : ℕ) (C : ℕ+)

/-- Choose the original sender's implementation of the distinguishing
instrument once for this attacker at each length, before sampling any copy. -/
abbrev Reflection := ∀ n, InstrumentReflection.Implementation (J.circuit (protocol (I := I) (f := f)) p n)

private abbrev params (U : Reflection (I := I) (f := f) J p) (n : ℕ)
    (h : (grid (I := I) (f := f)).normal n = true) :=
  PhysicalSender.parameters I f n h sign k (J.circuit (protocol (I := I) (f := f)) p n) (U n)

private abbrev native (U : Reflection (I := I) (f := f) J p) (n : ℕ)
    (h : (grid (I := I) (f := f)).normal n = true) :=
  let b := HeavyPooledBudget.bits (d := d) n (a+2) C
  (((params J p sign k U n h).setup b).input b).native

structure Extractor (U : Reflection (I := I) (f := f) J p) where
  procedure : ∀ n h c j, CHVNativeEndpoint.Procedure (native J p sign k a C U n h) c j
  chv : ∀ n h c j, (procedure n h c j).Extracts C (inversePower n a / 2)

variable {J p sign k a C} {U : Reflection (I := I) (f := f) J p}
def Extractor.family (E : Extractor J p sign k a C U) :
    CHVPhysicalFamily.Family I f sign k a (fun _ => C) where
  sender := params J p sign k U
  procedure := E.procedure
  chv := E.chv

structure Uniform (E : Extractor J p sign k a C U) (M : ComputationModel d) where
  inverter : CHVPhysicalFamily.Inverter E.family M
  attack : F.Attack
  registered : UniformCollisionBackend.Registration F attack E.family.fixed.collision

variable (J) (efficient : BitProtocol → Prop) (live : BitProtocol → ℕ → Transcript → Bool)

structure Backend (I : Index F) (f : FunctionFamily d) (M : ComputationModel d) where
  estimates : FiniteGateCompiler.Estimates
  honest : efficient (OwfCommit.PublicModel.Protocol I f)
  stopping : ∀ n, live (OwfCommit.PublicModel.Protocol I f) n = (ExchangeGrammar.rule I.wire f).valid n
  hash : NativeTargetHash.ClassicalTargetReduction F M f
  width : ∃ c l : ℕ, ∀ n, F.input n ≤ c*(n+1)^l
  constant : ℕ+
  reflection : ∀ p, Reflection (I := I) (f := f) J p
  compile : ∀ (p : J.Program) (sign : Bool) (k a : ℕ),
    ∃ E : Extractor J p sign k a constant (reflection p), Nonempty (Uniform E M)

variable {J efficient live}

def Backend.reductions (K : Backend J efficient live I f M)
    (imageWidth : ∃ c l : ℕ, ∀ n, d n ≤ c*(n+1)^l) :
    PublicRepairSchedule.Implementation I f (model M) (J.semantics efficient live) := by
  apply FixedCHVCompiler.reductionsOf K.estimates K.honest K.hash K.width imageWidth (fun _ => K.constant)
  · exact ⟨K.constant,0,Eventually.of_forall fun _ => by simp⟩
  · intro p sign k a
    obtain ⟨E,⟨H⟩⟩ := K.compile p sign k a
    refine ⟨E.family.fixed,⟨{ inverter := H.inverter.implementation, attack := H.attack,
                              registration := H.registered, openings := ?_ }⟩⟩
    exact Eventually.of_forall fun n h => ⟨RootScheduledOpening.ofInterpreter
      (params J p sign k (K.reflection p) n h) J efficient live p rfl (K.stopping n)⟩

theorem commitment (hf : IsPostQuantumOWF M f) (K : Backend J efficient live I f M) :
    efficient (OwfCommit.PublicModel.Protocol I f) ∧ PerfectlyCorrect (OwfCommit.PublicModel.Protocol I f) ∧
      StatisticallyHiding (J.semantics efficient live).execution (OwfCommit.PublicModel.Protocol I f) ∧
      CollapseBinding (J.semantics efficient live).execution (OwfCommit.PublicModel.Protocol I f) :=
  PublicRepairSchedule.commitment I f ((owf_iff M f).mpr hf) (K.reductions hf.outputLength)

theorem commitment_of_construction (M : ComputationModel d) (J : Interpreter) (efficient : BitProtocol → Prop)
    (live : BitProtocol → ℕ → Transcript → Bool)
    (build : ∀ f : FunctionFamily d, (∃ p : M.ClassicalP, M.eval p = f) →
      (∃ c k : ℕ, ∀ n, d n ≤ c*(n+1)^k) →
      ∃ (F : NativeTargetHash.Family) (I : Index F), Nonempty (Backend J efficient live I f M)) :
    MainClaim M (J.semantics efficient live).execution := by
  intro f hf
  obtain ⟨_,I,⟨K⟩⟩ := build f hf.computable hf.outputLength
  exact ⟨OwfCommit.PublicModel.Protocol I f,commitment hf K⟩

open ArgumentReduction ArgumentTheorem VerifiedSimulation in
theorem argument {K R} (D : WitnessPreservingReduction K R) (hf : IsPostQuantumOWF M f)
    (S : Backend J efficient live I f M) (P : ProverInstruments.Family R)
    (C : CircuitSoundness.Compilation D P (J.semantics efficient live).execution (OwfCommit.PublicModel.Protocol I f))
    (N : NativePrograms) {G : SimulatorCost.GateSet}
    (backend : GuessCircuitCost.Backend N G (OwfCommit.PublicModel.Protocol I f))
    {H : HonestClocks} (honest : HonestAccounting D (OwfCommit.PublicModel.Protocol I f) H) :
    CertifiedArgument.Conclusion D P (J.semantics efficient live).execution H
      (OwfCommit.PublicModel.Protocol I f) N backend.faithfulDilation (SourceSimulator.registerClock D backend.clock).time :=
  PublicRepairSchedule.argument I f D ((owf_iff M f).mpr hf) (S.reductions hf.outputLength) P C N backend honest

end
end OwfCommit.PhysicalCHVCompiler
