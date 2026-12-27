import OwfCommit.Extraction.CHV.FixedCHVExtraction
import OwfCommit.Extraction.CHV.FixedCHVGate
import OwfCommit.Recording.Roots.RootScheduledLoss

/-! Each uniform reduction fixes its CHV accuracy before receiving the
challenge. Only copies whose pair probability exceeds that accuracy
need an extraction guarantee. -/
namespace OwfCommit.FixedCHVCompiler

open NativeSenderOpening ProverInstruments PublicHashKey FixedCHVFamily Filter
open ApproximateInverter
open scoped Classical ENNReal
noncomputable section

open private OwfCommit.PublicModel.Protocol OwfCommit.PublicModel.allocation from OwfCommit.Binding.Reduction.PublicModel
open private OwfCommit.FiniteGateCompiler.normal OwfCommit.FiniteGateCompiler.N from OwfCommit.Circuits.Gates.FiniteGateCompiler

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {M : ComputationModel d} {B : SenderSemantics} {sign : Bool} {k a : ℕ} {C : ℕ → ℕ+}

structure Implementation (S : Family I f sign k a C) (p : B.Attack) where
  inverter : FixedCHVGate.Inverter S M
  attack : F.Attack
  registration : UniformCollisionBackend.Registration F attack S.collision
  openings : ∀ᶠ n in atTop, ∀ h, Nonempty (RootScheduledOpening.Original (S.sender n h) p)

def Implementation.ofInterpreter (S : Family I f sign k a C) (interp : Interpreter)
    (efficient : BitProtocol → Prop) (live : BitProtocol → ℕ → Transcript → Bool) (p : interp.Program)
    (inverter : FixedCHVGate.Inverter S M) (attack : F.Attack)
    (reg : UniformCollisionBackend.Registration F attack S.collision)
    (stopping : ∀ n, live (OwfCommit.PublicModel.Protocol I f) n = (ExchangeGrammar.rule I.wire f).valid n)
    (sender : ∀ᶠ n in atTop, ∀ h, (S.sender n h).circuit = interp.circuit (OwfCommit.PublicModel.Protocol I f) p n) :
    Implementation S (M := M) (B := interp.semantics efficient live) p where
  inverter := inverter
  attack := attack
  registration := reg
  openings := sender.mono fun n same h =>
    ⟨RootScheduledOpening.ofInterpreter (S.sender n h) interp efficient live p (same h) (stopping n)⟩

structure Backend (I : Index F) (f : FunctionFamily d) (M : ComputationModel d) (B : SenderSemantics) where
  estimates : FiniteGateCompiler.Estimates
  honest : B.uniformClassicalP (OwfCommit.PublicModel.Protocol I f)
  hash : NativeTargetHash.ClassicalTargetReduction F M f
  width : ∃ c l : ℕ, ∀ n, F.input n ≤ c*(n+1)^l
  constant : ℕ → ℕ+
  growth : ∃ c l : ℕ, ∀ᶠ n in atTop, (constant n : ℕ) ≤ c*(n+1)^l
  compile : ∀ (p : B.Attack) (sign : Bool) (k a : ℕ),
    ∃ S : Family I f sign k a constant, Nonempty (Implementation S (M := M) p)

/-- The probability argument uses the compiled inverter through its law on
the original OWF challenge, including aborts. -/
structure Programs (S : Family I f sign k a C) (p : B.Attack) where
  inverter : ApproximateInverter.Implementation M S.pooled
  attack : F.Attack
  registration : UniformCollisionBackend.Registration F attack S.collision
  openings : ∀ᶠ n in atTop, ∀ h, Nonempty (RootScheduledOpening.Original (S.sender n h) p)

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 2000 in
def reductionsOf (estimates : FiniteGateCompiler.Estimates)
    (honest : B.uniformClassicalP (OwfCommit.PublicModel.Protocol I f))
    (hash : NativeTargetHash.ClassicalTargetReduction F M f)
    (width : ∃ c l : ℕ, ∀ n, F.input n ≤ c*(n+1)^l)
    (imageWidth : ∃ c l : ℕ, ∀ n, d n ≤ c*(n+1)^l) (constant : ℕ → ℕ+)
    (growth : ∃ c l : ℕ, ∀ᶠ n in atTop, (constant n : ℕ) ≤ c*(n+1)^l)
    (compile : ∀ (p : B.Attack) (sign : Bool) (k a : ℕ),
      ∃ S : Family I f sign k a constant, Nonempty (Programs S (M := M) p)) :
    PublicRepairSchedule.Implementation I f (model M) B where
  efficient := honest
  target := ApproximateInverter.target hash
  hashInput := width
  compile p sign k := by
    obtain ⟨c,l,image⟩ := imageWidth
    obtain ⟨a,e,_,cal⟩ := FixedCHVBudget.calibration I f k constant width
      ⟨c,l,Eventually.of_forall image⟩ growth
    obtain ⟨S,⟨P⟩⟩ := compile p sign k a
    let machine : (model M).UniformQPT := ⟨S.pooled,P.inverter⟩
    refine ⟨⟨P.attack,machine,e,?_⟩⟩
    filter_upwards [P.openings,cal,eventually_ge_atTop (OwfCommit.FiniteGateCompiler.N (I := I) (f := f))]
      with n opening budget large
    let h := OwfCommit.FiniteGateCompiler.normal (I := I) (f := f) n large
    obtain ⟨small⟩ := opening h
    let G := S.sender n h
    let b := S.width n
    let X := (S.input n h).native
    let word := (G.setup b).word b
    let A := RootScheduledAnalysis.rootAnalysis G b estimates
    let openingMap := RootScheduledOpening.installed G b small
    refine ⟨{ normal := h
              recorder := X.recorder
              valid := X.valid word A.root
              scheduled := X.scheduled
              openingMap := HeavyRootCompatibility.operationalToInterface I f X.circuit n h X.reflects sign
                X.factory X.blank k _ X.estimates X.ref X.reference X.estimate X.repair openingMap
              implementsCollision := S.registered P.attack P.registration n large
              pairExtraction := ?_
              localRepair := (S.input n h).calibratedRepair word A.root (RootScheduledLoss.source_tails G b estimates) A.rates }⟩
    obtain ⟨threshold,_,_,_,gain,floor⟩ := budget
    have E := FixedCHVExtraction.ofCalibration S n h e threshold gain floor
    change PublicModel.Extraction f S.pooled n
      (OrderedPublic.forcedAverage I f n X.recorder.pair)
      (OwfCommit.PublicModel.allocation I f n k X.recorder.W / (X.recorder.T : ℝ)) (inversePower n e)
    rw [X.scheduled.1,X.scheduled.2.1]
    exact E

def Backend.reductions (K : Backend I f M B) (imageWidth : ∃ c l : ℕ, ∀ n, d n ≤ c*(n+1)^l) :
    PublicRepairSchedule.Implementation I f (model M) B :=
  reductionsOf K.estimates K.honest K.hash K.width imageWidth K.constant K.growth fun p sign k a => by
    obtain ⟨S,⟨P⟩⟩ := K.compile p sign k a
    exact ⟨S,⟨⟨P.inverter.implementation,P.attack,P.registration,P.openings⟩⟩⟩

theorem commitment (hf : IsPostQuantumOWF M f) (K : Backend I f M B) :
    B.uniformClassicalP (OwfCommit.PublicModel.Protocol I f) ∧ PerfectlyCorrect (OwfCommit.PublicModel.Protocol I f) ∧
      StatisticallyHiding B.execution (OwfCommit.PublicModel.Protocol I f) ∧ CollapseBinding B.execution (OwfCommit.PublicModel.Protocol I f) :=
  PublicRepairSchedule.commitment I f ((owf_iff M f).mpr hf) (K.reductions hf.outputLength)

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
  PublicRepairSchedule.argument I f D ((owf_iff M f).mpr hf) (S.reductions hf.outputLength) U C N backend honest

end
end OwfCommit.FixedCHVCompiler
