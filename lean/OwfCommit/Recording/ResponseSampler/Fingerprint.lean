import OwfCommit.Recording.ResponseSampler.Label
import OwfCommit.Recording.ResponseSampler.Option
import OwfCommit.Hashing.TargetReduction.Schedule
import OwfCommit.Protocol.HonestImplementation.Toeplitz
import OwfCommit.OneWayness.Normalization.Normalize

/-! Uniform evaluation of the public Toeplitz label and the record encoding. -/
namespace OwfCommit.ResponseSamplerFingerprint

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmFlush WordAlgorithmGrowth WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticPacket (cat)
open HonestImplementationBits (len width)
open MeasuredProgramPlan (Plan Bounded)
open RoundSchedulePlan (bytes)
open VerifierInputList (Commands)
open VerifierInputLoad (gatesOf)
open WordAlgorithmPredicate (branch natLt)
open WordAlgorithmSum (numEq)
open GateArithmeticTable (source room)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
open ResponseSamplerLabel (Reading Seed read code)
open FiniteGateSet (basis)
open FairTapeMachine (append)
open PublicHashKey (Index)
open LengthNormalization (Secure)
open TargetReductionSchedule (Num)

variable {X : Type} {r n d b : X → ℕ} {u : X → Word}

theorem width (input : Fits r u) (N : Num r u n) (B : Num r u b) :
    Num r u (fun x => ResponseSamplerLabel.width (n x) (b x)) :=
  plus input (plus input (HonestImplementationCompute.out input N (number input 0)) B) (number input 1)

theorem fingerprint {g : ∀ x, Seed (d x) (b x)} {y : ∀ x, Bits (d x)}
    (input : Fits r u) (B : Num r u b)
    (G : Computes r u (fun x => List.ofFn ((basis _).symm (g x))))
    (Y : Computes r u (fun x => List.ofFn (y x))) :
    Computes r u (fun x => List.ofFn
      ((basis (b x)).symm (LoggedFingerprint.fingerprint (d x) (b x) (g x) (y x)))) := by
  apply (HonestImplementationToeplitz.matrix (seed := fun x => (basis _).symm (g x))
    (y := y) input G Y B).output
  intro x
  simp [LoggedFingerprint.fingerprint,TreeSourceExtraction.fingerprints,
    FiniteGateSet.basis,NPFastBinary.binary_eq]

theorem yes_eq (n b : ℕ) (z : Fin (ProtectedMiss.indicesAt n)) (y : Fin (2^b)) :
    List.ofFn (code n b (some (z,y))) = true ::
      (List.ofFn ((basis (ThresholdParameters.output n 0)).symm z) ++ List.ofFn ((basis b).symm y)) := by
  simp [code,ResponseSamplerLabel.encode,List.ofFn_succ,FairTapeMachine.append_cells]

theorem no (input : Fits r u) (N : Num r u n) (B : Num r u b) :
    Computes r u (fun x => List.ofFn (code (n x) (b x) none)) := by
  apply (uniformBits input (width input N B) false).output
  intro x
  exact (List.ofFn_const _ false).symm

theorem yes {g : ∀ x, Seed (d x) (b x)} {y : ∀ x, Bits (d x)}
    {z : ∀ x, Fin (ProtectedMiss.indicesAt (n x))}
    (input : Fits r u) (B : Num r u b)
    (G : Computes r u (fun x => List.ofFn ((basis _).symm (g x))))
    (Y : Computes r u (fun x => List.ofFn (y x)))
    (Z : Computes r u (fun x => List.ofFn ((basis (ThresholdParameters.output (n x) 0)).symm (z x)))) :
    Computes r u (fun x => List.ofFn (code (n x) (b x)
      (some (z x,LoggedFingerprint.fingerprint (d x) (b x) (g x) (y x))))) := by
  apply (cat input (literal input [true]) (cat input Z
    (fingerprint (g := g) (y := y) input B G Y))).output
  intro x
  exact (yes_eq _ _ _ _).symm

end
end OwfCommit.ResponseSamplerFingerprint
