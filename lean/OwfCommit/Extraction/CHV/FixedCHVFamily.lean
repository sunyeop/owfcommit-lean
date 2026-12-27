import OwfCommit.Extraction.CHV.FixedCHVEndpoint
import OwfCommit.Recording.Roots.RootScheduledAnalysis
import OwfCommit.Recording.Roots.RootScheduledOpening

/-! The recorder, terminal readout and collision controller for one public
extraction accuracy. Both the accuracy and the fingerprint width are
fixed before sampling a component, a copy or a challenge. -/
namespace OwfCommit.FixedCHVFamily

open NativeSenderOpening ProverInstruments PublicHashKey RootScheduledSetup
open PublicModelAsymptotic
open scoped Classical ENNReal
noncomputable section

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {sign : Bool} {k a : ℕ} {C : ℕ → ℕ+}
private abbrev grid (I : Index F) (f : FunctionFamily d) := ProtocolGrid.schedule I.wire f
private abbrev bits (d : ℕ → ℕ) (a : ℕ) (C : ℕ → ℕ+) (n : ℕ) :=
  HeavyPooledBudget.bits (d := d) n (a+2) (C n)

structure Family (I : Index F) (f : FunctionFamily d) (sign : Bool) (k a : ℕ) (C : ℕ → ℕ+) where
  sender : ∀ n h, Parameters I f n h sign k
  endpoint : ∀ n h (c : Fin ((grid I f).componentsPred n+1)) (j : Fin ((grid I f).repetitionsPred n+1)),
    let b := bits d a C n
    FixedCHVEndpoint.FixedEndpoint (((sender n h).setup b).input b).native (C n) (inversePower n a / 2) c j

namespace Family
variable (S : Family I f sign k a C)

abbrev width (_ : Family I f sign k a C) (n : ℕ) := bits d a C n
abbrev input (n : ℕ) (h : (grid I f).normal n = true) := ((S.sender n h).setup (S.width n)).input (S.width n)

def read (n : ℕ) : HeavyPooledInversion.Local I f n := fun c j =>
  if h : (grid I f).normal n = true then (S.endpoint n h c j).read else fun _ => PMF.pure none

def pooled : InverterLaw d := HeavyPooledInversion.pooled I f S.read

open private OwfCommit.FiniteGateCompiler.normal OwfCommit.FiniteGateCompiler.exponent
  OwfCommit.FiniteGateCompiler.N from OwfCommit.Circuits.Gates.FiniteGateCompiler

def collision : UniformCollisionBackend.Attack F :=
  UniformCollisionPublic.heavyFamily (OwfCommit.FiniteGateCompiler.normal (I := I) (f := f))
    (fun n h => (S.input n (OwfCommit.FiniteGateCompiler.normal (I := I) (f := f) n h)).native.recorder)
    (fun n => OwfCommit.FiniteGateCompiler.exponent (I := I) (f := f) n k)
    (fun n _ => ((S.input n _).native.scheduled).1)

theorem registered (attack : F.Attack)
    (registration : UniformCollisionBackend.Registration F attack S.collision) (n : ℕ)
    (large : OwfCommit.FiniteGateCompiler.N (I := I) (f := f) ≤ n) :
    (S.input n (OwfCommit.FiniteGateCompiler.normal (I := I) (f := f) n large)).native.recorder.collision =
      F.targetHashGame.experiment attack n :=
  UniformCollisionPublic.registered_heavy_game _ _ _ _ registration n large

end Family
end
end OwfCommit.FixedCHVFamily
