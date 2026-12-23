import V19HeavyPooledBudget
import V19OperationalPooledCHV
import V19HeavyRootCompatibility
import V19HeavyCollisionProgram

/-! The public theorem for the shared native recorder. The compiler
supplies physical programs and local repair guarantees. All public
thresholds, source readouts and the probability loss from copy selection
are derived for those programs. -/
namespace OwfCommit.V19NativeAssembly

open V19PublicKey V19OperationalPooledCHV Filter
open ArgumentReduction ArgumentTheorem VerifiedSimulation
open scoped Classical
noncomputable section

open private OwfCommit.V19PublicModel.Protocol OwfCommit.V19PublicModel.allocation from V19PublicModel

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
private abbrev A := V19Grid.schedule I.wire f


variable {M : ComputationModel d} {B : SenderSemantics}

/-- Evidence for one run of the physical compiler at a normal length. -/
structure Run {n : ℕ} {normal : (A I f).normal n = true} {sign : Bool} {k b : ℕ}
    (a : B.Attack) (attack : F.Attack) (X : V19OperationalPooledCHV.Native I f n normal sign k b) where
  word : X.ReachedRootLaw
  root : X.RootRepair
  opening : OpeningRepresentation.Map
    (NativeSenderOpening.test X.circuit (OwfCommit.V19PublicModel.Protocol I f) n ((V19Abort.rule I.wire f).valid n))
    (B.openingTest (OwfCommit.V19PublicModel.Protocol I f) a n)
  stages : V19HeavyCollisionProgram.Stages X.recorder attack
  repair : V19PublicRepairSchedule.Repair X.recorder (X.valid word root)
    (V19PublicRepairSchedule.nativeCutoff X.recorder k)

/-- One realization across all lengths, with no per-length choice of the
inverter or of the first- and second-stage collision attacker. -/
structure Programs (a : B.Attack) (sign : Bool) (k exponent : ℕ) (C : ℕ → ℕ+) where
  family : V19OperationalPooledCHV.Family I f sign k (fun n => V19HeavyPooledBudget.bits (d := d) n exponent (C n)) C
  inverter : M.UniformQPT
  inverts : M.run inverter = family.pooled
  collision : F.Attack
  runs : ∀ᶠ n in atTop, ∀ normal, Nonempty (Run I f a collision (family.length n normal))

/-- The hash reduction and uniform gate implementations belong to the
machine model. The CHV constant may have a polynomial length bound. -/
structure Backend (M : ComputationModel d) (B : SenderSemantics) where
  honest : B.uniformClassicalP (OwfCommit.V19PublicModel.Protocol I f)
  target : NativeTargetHash.ClassicalTargetReduction F M f
  hashWidth : ∃ c l : ℕ, ∀ n, F.input n ≤ c*(n+1)^l
  constant : ℕ → ℕ+
  growth : ∃ c l : ℕ, ∀ᶠ n in atTop, (constant n : ℕ) ≤ c*(n+1)^l
  compile : ∀ (a : B.Attack) (sign : Bool) (k exponent : ℕ),
    Nonempty (Programs I f (M := M) a sign k exponent constant)

def Backend.implementation (S : Backend I f M B)
    (image : ∃ c l : ℕ, ∀ n, d n ≤ c*(n+1)^l) : V19PublicRepairSchedule.Implementation I f M B where
  efficient := S.honest
  target := S.target
  hashInput := S.hashWidth
  compile a sign k := by
    obtain ⟨c,l,image⟩ := image
    obtain ⟨v,e,_,cal⟩ := V19HeavyPooledBudget.calibration I f k S.constant S.hashWidth
      ⟨c,l,Eventually.of_forall image⟩ S.growth
    obtain ⟨p⟩ := S.compile a sign k v
    refine ⟨⟨p.collision,p.inverter,e,?_⟩⟩
    filter_upwards [p.runs,cal,V19Parameters.eventual_normal] with n compiled budget regular
    have normal := (V19Grid.normal_iff I.wire f n).mpr regular
    obtain ⟨h⟩ := compiled normal
    let X := p.family.length n normal
    refine ⟨p.family.repairLength a p.collision p.inverter p.inverts n e normal
      (X.valid h.word h.root) (V19HeavyRootCompatibility.operationalToInterface I f X.circuit n normal X.reflects sign
        X.factory X.blank k _ X.estimates X.ref X.reference X.estimate X.repair h.opening)
      h.stages.implementsCollision h.repair ?_⟩
    rw [X.scheduled.1,X.scheduled.2.1]
    change inversePower n e ≤ (V19HeavyPooledBudget.threshold I f n k /
      (V19OrderedPublic.repetitionCount I f n : ℝ))^2 / _ - _
    simpa only [V19SourceBudget.cast_denominator,V19HeavyPooledCHV.denominator,V19HeavyPooledCHV.fingerprintLoss]
      using budget.2

theorem commitment (hf : IsPostQuantumOWF M f) (S : Backend I f M B) :
    B.uniformClassicalP (OwfCommit.V19PublicModel.Protocol I f) ∧ PerfectlyCorrect (OwfCommit.V19PublicModel.Protocol I f) ∧
      StatisticallyHiding B.execution (OwfCommit.V19PublicModel.Protocol I f) ∧ CollapseBinding B.execution (OwfCommit.V19PublicModel.Protocol I f) :=
  V19PublicRepairSchedule.commitment I f hf (S.implementation I f hf.outputLength)

omit I f in
theorem mainClaim (M : ComputationModel d) (B : SenderSemantics)
    (build : ∀ f : FunctionFamily d, (∃ p : M.ClassicalP, M.eval p = f) →
      (∃ c k : ℕ, ∀ n, d n ≤ c*(n+1)^k) →
      ∃ (F : NativeTargetHash.Family) (I : Index F), Nonempty (Backend I f M B)) :
    MainClaim M B.execution := by
  intro f hf
  obtain ⟨_,I,⟨S⟩⟩ := build f hf.computable hf.outputLength
  exact ⟨OwfCommit.V19PublicModel.Protocol I f,commitment I f hf S⟩

theorem argument {K R} (D : WitnessPreservingReduction K R) (hf : IsPostQuantumOWF M f) (S : Backend I f M B)
    (U : ProverInstruments.Family R) (C : CircuitSoundness.Compilation D U B.execution (OwfCommit.V19PublicModel.Protocol I f))
    (N : NativePrograms) {G : SimulatorCost.GateSet} (backend : GuessCircuitCost.Backend N G (OwfCommit.V19PublicModel.Protocol I f))
    {H : HonestClocks} (honest : HonestAccounting D (OwfCommit.V19PublicModel.Protocol I f) H) :
    CertifiedArgument.Conclusion D U B.execution H (OwfCommit.V19PublicModel.Protocol I f) N backend.faithfulDilation
      (SourceSimulator.registerClock D backend.clock).time :=
  V19PublicRepairSchedule.argument I f D hf (S.implementation I f hf.outputLength) U C N backend honest

end
end OwfCommit.V19NativeAssembly

