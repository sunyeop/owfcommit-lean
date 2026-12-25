import V19FinishProofLabel
import V19SlotProofFinalTarget
import V19TagProofTarget
import V19ResponderProofCell

/-! Reconstruct the candidate seed from the public IH label before
comparing its tag with the one obtained from the measured image. -/
namespace OwfCommit.V19FinishProof
open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofJoin
open V19RoutineProofFlush V19RoutineProofRelease V19RoutineProofSlice
open V19RoutineProofHistory (History)
open V19TargetProofSchedule (Num)
open V19FairTapeMachine (WidthCode)
open V19PadProofNormalize (Secure)
open V19PublicKey (Index)
open V19CircuitProofPacket (cat)
open V19FiniteGateSet (basis)
open InteractiveHashing NativeIHSource
open V19ResponderProofLabel (Seed code)
open V19RecordProofSetup (installed)
open V19HeavyFreshTrial (Opened)
open V19ProtectedMiss (sitesAt indicesAt)
open V19ResponderProofCell (entry)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 450000
set_option maxRecDepth 3000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] V19Grid.schedule
open private OwfCommit.V19SourceExtraction.join_wire from V19SourceExtraction
open private OwfCommit.V19HeavyValidOpenings.valueAt from V19HeavyValidOpenings

theorem label_seed {e q s h : ℕ} (F : Format (Fin 1) e q s h)
    (v : Bits q) :
    (List.ofFn v).take (q-F.width 0) = List.ofFn (F.labelSeed 0 v) := by
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp [Format.labelSeed]

variable {X : Type} {r n a b : X → ℕ} {u : X → Word}
    {d : ℕ → ℕ} {f : FunctionFamily d} {F : NativeTargetHash.Family} {I : Index F}
    {normal : ∀ x, (V19Grid.schedule I.wire f).normal (n x) = true} {sign : X → Bool}
    (G : ∀ x, V19RootScheduledSetup.Parameters I f (n x) (normal x) (sign x) (a x))
    (c : ∀ x, Fin ((V19Grid.schedule I.wire f).componentsPred (n x)+1))
    (j : ∀ x, Fin ((V19Grid.schedule I.wire f).repetitionsPred (n x)+1))
    (p : ∀ x, Choice (installed (G x) (b x)).T (sitesAt I f (n x))
      (installed (G x) (b x)).padded)
    (τ : ∀ x, PublicTranscript (V19SourceExtraction.pivots (n x) (d (n x)))
      (V19Parameters.output (n x) 0))

local notation "P₀" => (fun x => V19OperationalPooledCHV.program
  ((((G x).setup (b x)).input (b x)).native) (c x) (j x) (PMF.pure (0 : Fin 1)))
local notation "idx" => (fun x => ((P₀) x).index)
local notation "fmt" => (fun x => ((P₀) x).format)

theorem allowed_code (K : V19IndexedWireHash.Code I) (input : Fits r u)
    (N : Num r u n) (C : Num r u (fun x => (c x).val))
    (R : History r u (fun x => encodeFrom 0 (τ x)))
    (v : ∀ x, Fin (indicesAt (n x))) (y : ∀ x, Bits (d (n x)))
    (Z : Computes r u (fun x => List.ofFn ((basis (V19Parameters.output (n x) 0)).symm (v x))))
    (Y : Computes r u (fun x => List.ofFn (y x))) :
    Computes r u (fun x => [allowed (G x) (b x) (c x) (j x) (τ x) (v x) (y x)]) := by
  let z := fun x => lookupIndex ((idx) x) (τ x) (v x)
  let s := fun x => ((fmt) x).labelSeed 0 (z x)
  have index : Computes r u (fun x => List.ofFn ((idx) x (v x))) := by
    apply Z.output
    intro x
    rw [show basis (V19Parameters.output (n x) 0) = PermutationDecoder.binary _ from V19NPFastBinary.binary_eq _]
    rfl
  have L : Computes r u (fun x => List.ofFn (z x)) :=
    (V19HonestProofLookup.lookup input R index).output (fun x =>
      V19SlotProofFinalTarget.lookup_wire ((idx) x) (τ x) (v x))
  have D := V19HonestProofBits.width (y := y) input Y
  have M := V19TagProof.seed normal c j K input N D C
  have S : Computes r u (fun x => List.ofFn (s x)) :=
    (take input L M).output fun x => label_seed ((fmt) x) (z x)
  have H := V19TagProof.label normal c j K input N C (y := y) (s := s) Y S
  have B : Computes r u (fun x => List.ofFn (((fmt) x).label 0 (s x) (y x))) :=
    (cat input S H).output fun x =>
      (OwfCommit.V19SourceExtraction.join_wire ((fmt) x) 0 (s x) (((fmt) x).hash 0 (s x) (y x))).symm
  exact V19RoutineProofEqual.bits input L B

end
end OwfCommit.V19FinishProof
