import OwfCommit.Recording.Roots.FreshRootPrefix

/-! The public commitment and statistical zero-knowledge argument using the
root recorder with fresh private slots and a calibrated physical repair. -/
namespace OwfCommit.FreshRootCompiler

open ClassicalInteraction NativeSenderOpening PublicHashKey ProverInstruments SourceRootReadout FreshRootSetup Filter
open scoped Classical ENNReal
noncomputable section
open private OwfCommit.PublicModel.Protocol from OwfCommit.Binding.Reduction.PublicModel
variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d} {sign : Bool} {k : ℕ}
private abbrev grid (I : Index F) (f : FunctionFamily d) := ProtocolGrid.schedule I.wire f

private abbrev width (v : ℕ) (C : ℕ → ℕ+) (n : ℕ) := HeavyPooledBudget.bits (d := d) n v (C n)

structure Family (I : Index F) (f : FunctionFamily d) (sign : Bool) (k v : ℕ) (C : ℕ → ℕ+) where
  setup : ∀ n h, Setup I f n h sign k
  endpoints : ∀ n h (c : Fin ((grid I f).componentsPred n + 1)) (j : Fin ((grid I f).repetitionsPred n + 1)),
    OperationalPooledCHV.Endpoint ((setup n h).input (width (d := d) v C n)).native (C n) c j

variable {v : ℕ} {C : ℕ → ℕ+} (S : Family I f sign k v C)
def Family.description : FiniteGateCompiler.Description I f sign k v C where
  sender n h := (S.setup n h).sender
  endpoints := S.endpoints

variable {M : ComputationModel d} {B : SenderSemantics}

section Run
variable (a : B.Attack) (n : ℕ) (h : (grid I f).normal n = true)
local notation "X" => (Setup.input (Family.setup S n h) (width (d := d) v C n))
/-- The remaining root estimates refer to actual reached prefixes. The
root word law, capacity and entrance score are already supplied. -/
structure LocalRun where
  analysis : FreshRootPrefix.RootAnalysis (S.setup n h) (width (d := d) v C n)
  opening : (X).OpeningMap a

def LocalRun.toLocal (P : LocalRun S a n h) : FiniteGateCompiler.Local S.description a n h where
  word := (S.setup n h).word _
  root := P.analysis.root
  rates := P.analysis.rates
  opening := P.opening

end Run

structure Implementation (a : B.Attack) where
  inverter : FiniteGateCompiler.Inverter S.description M
  attack : F.Attack
  registration : UniformCollisionBackend.Registration F attack S.description.collision
  localRuns : ∀ᶠ n in atTop, ∀ h, Nonempty (LocalRun S a n h)

def Implementation.compiled {a : B.Attack} (P : Implementation S (M := M) a) :
    FiniteGateCompiler.Compiled S.description (M := M) a where
  inverter := P.inverter
  attack := P.attack
  registration := P.registration
  localRuns := P.localRuns.mono fun n runs h => (runs h).map fun r => r.toLocal S a n h

structure Backend (I : Index F) (f : FunctionFamily d) (M : ComputationModel d) (B : SenderSemantics) where
  estimates : FiniteGateCompiler.Estimates
  honest : B.uniformClassicalP (OwfCommit.PublicModel.Protocol I f)
  hash : NativeTargetHash.ClassicalTargetReduction F M f
  width : ∃ c l : ℕ, ∀ n, F.input n ≤ c*(n+1)^l
  constant : ℕ → ℕ+
  growth : ∃ c l : ℕ, ∀ᶠ n in atTop, (constant n : ℕ) ≤ c*(n+1)^l
  compile : ∀ (a : B.Attack) (sign : Bool) (k v : ℕ),
    ∃ S : Family I f sign k v constant, Nonempty (Implementation S (M := M) a)

def Backend.toBackend (P : Backend I f M B) : FiniteGateCompiler.Backend I f M B where
  estimates := P.estimates
  honest := P.honest
  hash := P.hash
  width := P.width
  constant := P.constant
  growth := P.growth
  compile a sign k v := by
    obtain ⟨S,⟨K⟩⟩ := P.compile a sign k v
    exact ⟨S.description,⟨K.compiled S⟩⟩

theorem commitment (hf : IsPostQuantumOWF M f) (P : Backend I f M B) :
    B.uniformClassicalP (OwfCommit.PublicModel.Protocol I f) ∧ PerfectlyCorrect (OwfCommit.PublicModel.Protocol I f) ∧
      StatisticallyHiding B.execution (OwfCommit.PublicModel.Protocol I f) ∧ CollapseBinding B.execution (OwfCommit.PublicModel.Protocol I f) :=
  FiniteGateCompiler.commitment hf P.toBackend

theorem commitment_of_construction (M : ComputationModel d) (B : SenderSemantics)
    (build : ∀ f : FunctionFamily d, (∃ p : M.ClassicalP, M.eval p = f) →
      (∃ c k : ℕ, ∀ n, d n ≤ c*(n+1)^k) →
      ∃ (F : NativeTargetHash.Family) (I : Index F), Nonempty (Backend I f M B)) :
    MainClaim M B.execution :=
  FiniteGateCompiler.commitment_of_construction M B fun f p w => by
    obtain ⟨F,I,⟨K⟩⟩ := build f p w
    exact ⟨F,I,⟨K.toBackend⟩⟩

open ArgumentReduction ArgumentTheorem VerifiedSimulation in
theorem argument {K R} (D : WitnessPreservingReduction K R) (hf : IsPostQuantumOWF M f) (S : Backend I f M B)
    (U : ProverInstruments.Family R) (C : CircuitSoundness.Compilation D U B.execution (OwfCommit.PublicModel.Protocol I f))
    (N : NativePrograms) {G : SimulatorCost.GateSet} (backend : GuessCircuitCost.Backend N G (OwfCommit.PublicModel.Protocol I f))
    {H : HonestClocks} (honest : HonestAccounting D (OwfCommit.PublicModel.Protocol I f) H) :
    CertifiedArgument.Conclusion D U B.execution H (OwfCommit.PublicModel.Protocol I f) N backend.faithfulDilation
      (SourceSimulator.registerClock D backend.clock).time :=
  FiniteGateCompiler.argument D hf S.toBackend U C N backend honest

end
end OwfCommit.FreshRootCompiler
