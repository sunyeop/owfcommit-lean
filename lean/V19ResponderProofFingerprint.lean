import V19ResponderProofLabel
import V19ResponderProofOption
import V19TargetProofSchedule
import V19HonestProofToeplitz
import V19PadProofNormalize

/-! Uniform evaluation of the public Toeplitz label and the record encoding. -/
namespace OwfCommit.V19ResponderProofFingerprint

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofFlush V19RoutineProofGrowth V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofPacket (cat)
open V19HonestProofBits (len width)
open V19FlowProofPlan (Plan Bounded)
open V19ScheduleProofPlan (bytes)
open V19DecodeProofList (Commands)
open V19DecodeProofLoad (gatesOf)
open V19RoutineProofPredicate (branch natLt)
open V19RoutineProofSum (numEq)
open V19CircuitProofTable (source room)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
open V19ResponderProofLabel (Reading Seed read code)
open V19FiniteGateSet (basis)
open V19FairTapeMachine (append)
open V19PublicKey (Index)
open V19PadProofNormalize (Secure)
open V19TargetProofSchedule (Num)

variable {X : Type} {r n d b : X → ℕ} {u : X → Word}

theorem width (input : Fits r u) (N : Num r u n) (B : Num r u b) :
    Num r u (fun x => V19ResponderProofLabel.width (n x) (b x)) :=
  plus input (plus input (V19HonestProofCompute.out input N (number input 0)) B) (number input 1)

theorem fingerprint {g : ∀ x, Seed (d x) (b x)} {y : ∀ x, Bits (d x)}
    (input : Fits r u) (B : Num r u b)
    (G : Computes r u (fun x => List.ofFn ((basis _).symm (g x))))
    (Y : Computes r u (fun x => List.ofFn (y x))) :
    Computes r u (fun x => List.ofFn
      ((basis (b x)).symm (V19LoggedFingerprint.fingerprint (d x) (b x) (g x) (y x)))) := by
  apply (V19HonestProofToeplitz.matrix (seed := fun x => (basis _).symm (g x))
    (y := y) input G Y B).output
  intro x
  simp [V19LoggedFingerprint.fingerprint,V19SourceExtraction.fingerprints,
    V19FiniteGateSet.basis,V19NPFastBinary.binary_eq]

theorem yes_eq (n b : ℕ) (z : Fin (V19ProtectedMiss.indicesAt n)) (y : Fin (2^b)) :
    List.ofFn (code n b (some (z,y))) = true ::
      (List.ofFn ((basis (V19Parameters.output n 0)).symm z) ++ List.ofFn ((basis b).symm y)) := by
  simp [code,V19ResponderProofLabel.encode,List.ofFn_succ,V19FairTapeMachine.append_cells]

theorem no (input : Fits r u) (N : Num r u n) (B : Num r u b) :
    Computes r u (fun x => List.ofFn (code (n x) (b x) none)) := by
  apply (uniformBits input (width input N B) false).output
  intro x
  exact (List.ofFn_const _ false).symm

theorem yes {g : ∀ x, Seed (d x) (b x)} {y : ∀ x, Bits (d x)}
    {z : ∀ x, Fin (V19ProtectedMiss.indicesAt (n x))}
    (input : Fits r u) (B : Num r u b)
    (G : Computes r u (fun x => List.ofFn ((basis _).symm (g x))))
    (Y : Computes r u (fun x => List.ofFn (y x)))
    (Z : Computes r u (fun x => List.ofFn ((basis (V19Parameters.output (n x) 0)).symm (z x)))) :
    Computes r u (fun x => List.ofFn (code (n x) (b x)
      (some (z x,V19LoggedFingerprint.fingerprint (d x) (b x) (g x) (y x))))) := by
  apply (cat input (literal input [true]) (cat input Z
    (fingerprint (g := g) (y := y) input B G Y))).output
  intro x
  exact (yes_eq _ _ _ _).symm

end
end OwfCommit.V19ResponderProofFingerprint

