import OwfCommit.Simulation.VerifierInput.Walk
import OwfCommit.Simulation.VerifierInput.Step

/-! A single finite procedure for extracting the list of validated commands and the unread suffix. -/
namespace OwfCommit.VerifierInputList

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmFlush WordAlgorithmGrowth WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticTable (room lift source extended)
open GateArithmeticPacket (cat)
open UniformWordMachine (Machine Result)
open HonestImplementationBits (len width)
open WordAlgorithmPredicate (Checks branch natEq natLt iteWord transfer)
open WordAlgorithmSum (numEq)
open WordAlgorithmEqual (words)
open WordAlgorithmFrame (leading leading_pack)
open WordAlgorithmScan (prefixLen wrap project)
open WordAlgorithmSequence (serial chunk total cost Data)
open FiniteGateSet
open GateStream (Block rawStep encodeStep encodeWord)
open SimulatorCost (Step)
open VerifierInputField (tag flag after gate peek first suffix unary)
open VerifierInputWalk (Steps Cursor piece next walk read)
open GraphWire (frame)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def saved {p : ℕ} (s : Cursor p) := frame (serial encodeStep (s.1.map rawStep)) ++ s.2

theorem saved_length (p : ℕ) (v : Word) (k : ℕ) :
    (saved (walk (p := p) ([],v) k)).length ≤ 4*v.length+3 := by
  have h := VerifierInputWalk.weight_walk p v k
  unfold VerifierInputWalk.weight at h
  rw [saved,List.length_append,GraphWire.frame_length,WordAlgorithmSequence.serial_size]
  omega

variable {X : Type} {r n q : X → ℕ} {u v w : X → Word}

abbrev Commands (r : X → ℕ) (u : X → Word) (l : X → List RawStep) :=
  Data r u (fun _ => encodeStep) l

theorem single (input : Fits r u) (V : Computes r u v) (Q : Computes r u (digits q)) :
    Commands r u (fun x => (piece (q x) (v x)).map rawStep) := by
  have S := VerifierInputStep.encode input V
  have ok := VerifierInputStep.valid input V Q
  have singleton := WordAlgorithmData.singleton (e := fun _ => encodeStep) (z := fun x => peek (v x)) input S
  have test := WordAlgorithmPredicate.not input (natLt input (len input V) (len input S))
  have Z : Commands r u (fun _ => []) := literal input [false]
  apply (iteWord input test (byBit input ok singleton Z) Z).output
  intro x
  simp only [VerifierInputWalk.piece_raw,not_lt,apply_ite (serial encodeStep)]

theorem advance {s : ∀ x, Cursor (q x)} (input : Fits r u) (Q : Computes r u (digits q))
    (S : Computes r u (fun x => saved (s x))) : Computes r u (fun x => saved (next (s x))) := by
  obtain ⟨L,R⟩ := project (v := fun x => serial encodeStep ((s x).1.map rawStep))
    (w := fun x => (s x).2) input S
  have V := drop input R (number input 1)
  have C := WordAlgorithmList.concatenate input
    (show Commands r u (fun x => (s x).1.map rawStep) from L) (single input V Q)
  have rest := drop input V (len input (VerifierInputStep.encode input V))
  apply (byBit input (first input R) (cat input (wrap input C) rest) S).output
  intro x
  simp only [next]
  split <;> simp only [saved,List.map_append]

theorem compiled (input : Fits r u) (V : Computes r u v) (Q : Computes r u (digits q)) :
    Computes r u (fun x => saved (walk (p := q x) ([],v x) (v x).length)) := by
  let f := fun x i => saved (walk (p := q x) ([],v x) i)
  let m := fun x => (v x).length
  have Z : Computes r u (fun x => f x 0) := cat input (literal input (frame [false])) V
  apply WordAlgorithmFold.fold (f := f) input (len input V) Z
  · have poly := ((const r 4).mul (fits_of_computes V input)).add (const r 3)
    exact (poly.restrict (fun i : Range m => i.1)).mono fun _ => saved_length ..
  · intro h H _ S
    have step := advance (s := fun i : Range m => walk (p := q i.1) ([],v i.1) i.2.val)
      h (H.seq (Q.restrict (fun i : Range m => i.1))) S
    exact step.output fun _ => congrArg saved (Function.iterate_succ_apply' ..).symm

theorem scan (input : Fits r u) (V : Computes r u v) (Q : Computes r u (digits q)) :
    Commands r u (fun x => (read (q x) (v x)).1.map rawStep) ∧
    Computes r u (fun x => (read (q x) (v x)).2) := by
  let s := fun x => walk (p := q x) ([],v x) (v x).length
  have h := project (v := fun x => serial encodeStep ((s x).1.map rawStep))
    (w := fun x => (s x).2) input (compiled input V Q)
  exact ⟨h.1,drop input h.2 (number input 1)⟩

theorem code_eq (l : List RawStep) : l.flatMap (fun s => true :: encodeStep s) ++ [false] = encodeWord l := by
  induction l with
  | nil => rfl
  | cons s l ih => simp only [List.flatMap_cons,List.cons_append,List.append_assoc,ih,encodeWord]

theorem code {l : X → List RawStep} (input : Fits r u) (L : Commands r u l) :
    Computes r u (fun x => encodeWord (l x)) := by
  have W := WordAlgorithmList.collect input L (g := fun _ s => true :: encodeStep s)
    (by intro Y p v i h _ _ S; exact (cat h (literal h [true]) S).output (fun _ => rfl))
  exact (cat input W (literal input [false])).output fun _ => code_eq _

end OwfCommit.VerifierInputList
