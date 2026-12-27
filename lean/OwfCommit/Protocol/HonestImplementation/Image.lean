import OwfCommit.Protocol.HonestImplementation.Classical
import OwfCommit.Machines.WordAlgorithms.Equal

/-! Compute the source image on arbitrary serialized messages with both length and zero-padding checks. -/
namespace OwfCommit.HonestImplementationImage

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open FairTapeMachine (WidthCode WidthProgram)
open GateArithmeticTable (room lift index source extended)
open WordAlgorithmSum (logTwo numEq testLt modulo)
open GateArithmeticPacket (cat)
open TwoPhaseCommitment InteractiveHashing HonestOpening
open HonestImplementationBits
open WordAlgorithmVector (eqWord)
open UniformInverter (ClassicalCode inputWord)
open ThresholdParameters (pad inputWidth image)
open WordAlgorithmPredicate HonestImplementationClassical
open IndexedHashCircuitValid (sized of_sized)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} (C : ClassicalCode d) {X : Type} {r n : X → ℕ} {u w : X → Word}

theorem complete (input : Fits r u) (N : Computes r u (digits n)) (V : Computes r u w)
    (D : Computes r u (digits fun x => d (n x))) (ok : ∀ x, ((w x).take (n x)).length = n x) :
    Computes r u (fun x => image (C.eval (n x)) (w x)) := by
  let v := fun x => sized ((w x).take (n x)) (ok x)
  have part (x : X) : List.ofFn (v x) = (w x).take (n x) := of_sized ..
  have read : Computes r u (fun x => List.ofFn (v x)) :=
    (take input V N).output fun x => (part x).symm
  have K := maximum input N D
  have padded := padding input read K
  have value := padding input (evaluate C input read D) K
  apply (iteWord input (WordAlgorithmEqual.words input padded V) value (literal input [])).output
  intro x
  rw [image,← part x,decodeBits_ofFn]
  rfl

theorem computed (input : Fits r u) (N : Computes r u (digits n)) (V : Computes r u w)
    (D : Computes r u (digits fun x => d (n x))) :
    Computes r u (fun x => image (C.eval (n x)) (w x)) := by
  let good (x : X) := ((w x).take (n x)).length = n x
  apply branch input (natEq input (len input (take input V N)) N)
  · let p := Subtype.val (p := good)
    exact complete C (Poly.restrict input p) (N.restrict p) (V.restrict p) (D.restrict p)
      (fun i => i.property)
  · let p := Subtype.val (p := fun x => ¬ good x)
    apply (literal (Poly.restrict input p) []).output
    intro i
    have bad : ((w i.val).take (n i.val)).length ≠ n i.val := i.property
    simp only [image,decodeBits,dite_eq_right bad]

theorem from_owf {f : FunctionFamily d}
    (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (W : WidthCode d) (input : Fits r u) (N : Computes r u (digits n)) (V : Computes r u w) :
    Computes r u (fun x => image (f (n x)) (w x)) := by
  obtain ⟨C,agree⟩ := hf.computable
  change ClassicalCode d at C
  change C.eval = f at agree
  rw [← agree]
  exact computed C input N V (WordAlgorithmWidth.invoke W input N)

end OwfCommit.HonestImplementationImage
