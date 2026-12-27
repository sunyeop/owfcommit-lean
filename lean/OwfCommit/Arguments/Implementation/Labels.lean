import OwfCommit.Arguments.Implementation.View
import OwfCommit.Arguments.Implementation.Readback
import OwfCommit.Arguments.Implementation.Grow
import OwfCommit.Recording.PhaseProbes.LoadEmit

/-! Compile the terminal view. The two classical routines are given a full basis bit vector after the unchanged request. The physical observer receives a binary natural and reconstructs this vector. -/
namespace OwfCommit.ArgumentImplementationLabels

open ClassicalInteraction
open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmFlush WordAlgorithmGrowth WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticPacket (cat)
open UniformWordMachine (Machine Result)
open HonestImplementationBits (len)
open WordAlgorithmSum (numEq)
open NPRowCodec (encodeNat encodeTranscript)
open RoundInputCodeBinary (encoded number_of_repr)
open WordAlgorithmScan (wrap project scan)
open GraphWire (frame encodeVector)
open ArgumentImplementationJobs (WritesLast Outcome gateBytes)
open ArgumentImplementationReadback (address restore)
open ArgumentImplementationView (last)
open ArgumentImplementationOutput (copy output)
open ArgumentImplementationPrepare (direct)
open GateStream (rawStep encodeStep)
open VerifierInputBlock (Fields)
open VerifierInputWalk (Steps)
open VerifierInputList (Commands)
open WordAlgorithmSequence (serial)
open WordAlgorithmList (concatenate)
open GateArithmeticTable (room)
open PhaseProbeLoad (load_emit)
open FiniteGateSet (basis)
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

variable {X : Type} {r n p : X → ℕ} {u c : X → Word} {t : X → Transcript}

theorem copy_bits (input : Fits r u) (P : Computes r u (digits p)) :
    Commands r u (fun x => (copy (p x)).map rawStep) := by
  apply load_emit (address := fun _ i => .inr i) input P P
  exact plus (room input P) (GateArithmeticTable.index input P) (number (room input P) 2)

theorem read_bits (w : ∀ x, Steps (p x)) (input : Fits r u)
    (P : Computes r u (digits p)) (W : Commands r u (fun x => (w x).map rawStep)) :
    Computes r u (fun x => (output (w x)).encode) := by
  have F : Fields r u (fun x => (output (w x)).description) := by
    refine ⟨plus input P P,?_,literal input [false],literal input [false]⟩
    apply (concatenate input W (copy_bits input P)).output
    intro x
    change serial encodeStep _ = serial encodeStep
      ((CHVStartupWirePadding.padWord (p x) (w x) ++ copy (p x)).map rawStep)
    rw [List.map_append,ArgumentImplementationGrow.pad_raw]
  exact F.bytes input

theorem prepare_bits (w : ∀ x, Steps (p x)) (input : Fits r u)
    (P : Computes r u (digits p)) (W : Commands r u (fun x => (w x).map rawStep)) :
    Computes r u (fun x => (direct (w x)).encode) := by
  have F : Fields r u (fun x => (direct (w x)).description) :=
    ⟨P,W,literal input [false],literal input [false]⟩
  exact F.bytes input

local notation "data" => gateBytes n t c

theorem generated (prepare read : ∀ x, Steps (p x)) (label : ∀ x, Fin (2^p x) → Word)
    (accept : ∀ x, Fin (2^p x) → Bool) (input : Fits n data)
    (P : Computes n data (digits p))
    (A : Commands n data (fun x => (prepare x).map rawStep))
    (B : Commands n data (fun x => (read x).map rawStep))
    (L : Computes (fun i : Outcome p => n i.1) (address data p) (fun i => label i.1 i.2))
    (Y : Computes (fun i : Outcome p => n i.1) (address data p) (fun i => [accept i.1 i.2])) :
    WritesLast n t c (fun x => last (p x) (prepare x) (read x) (label x) (accept x)) := by
  have U := restore input P
  exact ⟨prepare_bits prepare input P A,read_bits read input P B,U.seq Y,U.seq L⟩

end OwfCommit.ArgumentImplementationLabels
