import OwfCommit.Extraction.CandidateCheck.Label
import OwfCommit.Recording.TrialWires.FinalTarget
import OwfCommit.Extraction.Tags.Target
import OwfCommit.Recording.ResponseSampler.Cell

/-! Reconstruct the candidate seed from the public IH label before
comparing its tag with the one obtained from the measured image. -/
namespace OwfCommit.CandidateCheck
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin
open WordAlgorithmFlush WordAlgorithmRelease WordAlgorithmSlice
open WordAlgorithmHistory (History)
open TargetReductionSchedule (Num)
open FairTapeMachine (WidthCode)
open LengthNormalization (Secure)
open PublicHashKey (Index)
open GateArithmeticPacket (cat)
open FiniteGateSet (basis)
open InteractiveHashing NativeIHSource
open ResponseSamplerLabel (Seed code)
open RecorderControllerSetup (installed)
open HeavyFreshTrial (Opened)
open ProtectedMiss (sitesAt indicesAt)
open ResponseSamplerCell (entry)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 450000
set_option maxRecDepth 3000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ProtocolGrid.schedule
open private OwfCommit.TreeSourceExtraction.join_wire from OwfCommit.Extraction.TreeSourceExtraction
open private OwfCommit.HeavyValidOpenings.valueAt from OwfCommit.Recording.HeavySources.ValidOpenings

theorem label_seed {e q s h : ℕ} (F : Format (Fin 1) e q s h)
    (v : Bits q) :
    (List.ofFn v).take (q-F.width 0) = List.ofFn (F.labelSeed 0 v) := by
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp [Format.labelSeed]

variable {X : Type} {r n a b : X → ℕ} {u : X → Word}
    {d : ℕ → ℕ} {f : FunctionFamily d} {F : NativeTargetHash.Family} {I : Index F}
    {normal : ∀ x, (ProtocolGrid.schedule I.wire f).normal (n x) = true} {sign : X → Bool}
    (G : ∀ x, RootScheduledSetup.Parameters I f (n x) (normal x) (sign x) (a x))
    (c : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).componentsPred (n x)+1))
    (j : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred (n x)+1))
    (p : ∀ x, Choice (installed (G x) (b x)).T (sitesAt I f (n x))
      (installed (G x) (b x)).padded)
    (τ : ∀ x, PublicTranscript (TreeSourceExtraction.pivots (n x) (d (n x)))
      (ThresholdParameters.output (n x) 0))

local notation "P₀" => (fun x => OperationalPooledCHV.program
  ((((G x).setup (b x)).input (b x)).native) (c x) (j x) (PMF.pure (0 : Fin 1)))
local notation "idx" => (fun x => ((P₀) x).index)
local notation "fmt" => (fun x => ((P₀) x).format)

theorem allowed_code (K : IndexedWireHash.Code I) (input : Fits r u)
    (N : Num r u n) (C : Num r u (fun x => (c x).val))
    (R : History r u (fun x => encodeFrom 0 (τ x)))
    (v : ∀ x, Fin (indicesAt (n x))) (y : ∀ x, Bits (d (n x)))
    (Z : Computes r u (fun x => List.ofFn ((basis (ThresholdParameters.output (n x) 0)).symm (v x))))
    (Y : Computes r u (fun x => List.ofFn (y x))) :
    Computes r u (fun x => [allowed (G x) (b x) (c x) (j x) (τ x) (v x) (y x)]) := by
  let z := fun x => lookupIndex ((idx) x) (τ x) (v x)
  let s := fun x => ((fmt) x).labelSeed 0 (z x)
  have index : Computes r u (fun x => List.ofFn ((idx) x (v x))) := by
    apply Z.output
    intro x
    rw [show basis (ThresholdParameters.output (n x) 0) = PermutationDecoder.binary _ from NPFastBinary.binary_eq _]
    rfl
  have L : Computes r u (fun x => List.ofFn (z x)) :=
    (HonestImplementationLookup.lookup input R index).output (fun x =>
      TrialWireFinalTarget.lookup_wire ((idx) x) (τ x) (v x))
  have D := HonestImplementationBits.width (y := y) input Y
  have M := SourceTag.seed normal c j K input N D C
  have S : Computes r u (fun x => List.ofFn (s x)) :=
    (take input L M).output fun x => label_seed ((fmt) x) (z x)
  have H := SourceTag.label normal c j K input N C (y := y) (s := s) Y S
  have B : Computes r u (fun x => List.ofFn (((fmt) x).label 0 (s x) (y x))) :=
    (cat input S H).output fun x =>
      (OwfCommit.TreeSourceExtraction.join_wire ((fmt) x) 0 (s x) (((fmt) x).hash 0 (s x) (y x))).symm
  exact WordAlgorithmEqual.bits input L B

end
end OwfCommit.CandidateCheck
