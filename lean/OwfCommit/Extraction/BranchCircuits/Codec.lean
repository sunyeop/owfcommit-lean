import OwfCommit.Extraction.BranchCircuits.State
import OwfCommit.Extraction.BranchCircuits.Data

/-! Translate the emitted row into the chronological branch register.
Framing keeps its retained target and the current point separately
accessible even when the sender transcript has variable length. -/
namespace OwfCommit.BranchCircuitCodec

open ClassicalInteraction
open StackProgramCode (Word)
open MeasuredProgramPlan (Plan)
open ResponseSamplerLocal (constant bind)
open ResponseSamplerLoop (loop atTick update inside done)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open HonestSuffixCode (Point point cell payload)
open ResponseSamplerOption (encode byCode)
open RecorderConstructionNode (Row History tick next extend)
open RecorderConstructionBranch (Body run)
open WordAlgorithmCalc WordAlgorithmJoin
open WordAlgorithmGrowth (Poly const)
open WordAlgorithmSub (minus)
open WordAlgorithmMul (times)
open WordAlgorithmPredicate (natEq)
open WordAlgorithmSlice (take drop joinWords)
open WordAlgorithmScan (wrap project)
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmRelease (literal)
open GateArithmeticPacket (cat)
open ResponseSamplerData (Access Slots Serves)
open ResponseSamplerCompose (transform)
open RowSynthesisCodec (output)

open BranchCircuitState

variable {X : Type} {r n : X → ℕ} {u v prior : X → Word}
    {y : ∀ i, Bits (n i)} {q : X → Point}

theorem seed (input : Fits r u) (Y : Computes r u (fun i => List.ofFn (y i)))
    (Q : Computes r u (fun i => point (q i))) :
    Computes r u (fun i => encode record (initial [] (y i) (q i))) :=
  cat input (literal input [true,false]) (cat input (wrap input Y) Q)

theorem read (input : Fits r u) (N : Computes r u (digits n)) (V : Computes r u v) :
    Computes r u (fun i => List.ofFn (target (n i) (v i))) := by
  apply (take input (cat input V (WordAlgorithmBit.uniformBits input N false)) N).output
  exact fun _ => (target_list ..).symm

theorem project_pair {w : X → Word} (input : Fits r u)
    (P : Computes r u (fun i => joinWords (v i) (w i))) :
    Computes r u v ∧ Computes r u w := by
  obtain ⟨A,B⟩ := WordAlgorithmSlice.split (u := v) (v := w) (fits_of_computes P input)
  exact ⟨P.seq A,P.seq B⟩

theorem fields {z : ∀ i, Row Point (n i)} (input : Fits r u)
    (Z : Computes r u (fun i => RowSynthesisCodec.encode (z i))) :
    Computes r u (fun i => List.ofFn (z i).1 ++ [(z i).2.1]) ∧
    Computes r u (fun i => List.ofFn (Fin.tail (z i).2.2.2)) ∧
    Computes r u (fun i => point (z i).2.2.1) := by
  unfold RowSynthesisCodec.encode RowSynthesisCodec.coordinate at Z
  obtain ⟨A,B⟩ := project_pair input Z
  obtain ⟨T,R⟩ := project_pair input B
  obtain ⟨U,V⟩ := project_pair input R
  refine ⟨A,?_,cat input (wrap input U) V⟩
  apply (drop input T (number input 1)).output
  intro i
  rw [List.ofFn_succ]
  rfl

theorem update_code {o : ∀ i, Option (Row Point (n i))} (input : Fits r u)
    (P : Computes r u prior) (O : Computes r u (fun i => output (o i))) :
    Computes r u (fun i => encode record (save (prior i) (o i))) := by
  apply byCode (o := o) (e := fun _ => RowSynthesisCodec.encode) input O
  · intro Y a z h Z
    have F := input.restrict a
    obtain ⟨A,B,C⟩ := fields (z := z) F Z
    have W := cat F (P.restrict a) A
    exact (cat F (literal F [true]) (cat F (wrap F W) (cat F (wrap F B) C))).output
      (fun i => by rw [h i]; rfl)
  · intro Y a h
    exact (literal (input.restrict a) [false]).output (fun i => by rw [h i]; rfl)

theorem parse {z : X → Record} (input : Fits r u)
    (Z : Computes r u (fun i => record (z i))) :
    Computes r u (fun i => (z i).1) ∧ Computes r u (fun i => (z i).2.1) ∧
    Computes r u (fun i => point (z i).2.2) := by
  unfold record at Z
  obtain ⟨A,B⟩ := project input Z
  exact ⟨A,project input B⟩

theorem finish_code {o : X → State} (input : Fits r u)
    (O : Computes r u (fun i => encode record (o i))) : Computes r u (fun i => finish (o i)) := by
  apply byCode (o := o) (e := fun _ => record) input O
  · intro Y a z h Z
    have F := input.restrict a
    obtain ⟨A,_,C⟩ := parse (z := z) F Z
    exact (cat F (literal F [true]) (cat F (wrap F A) C)).output (fun i => by rw [h i]; rfl)
  · intro Y a h
    exact (literal (input.restrict a) [false]).output (fun i => by rw [h i]; rfl)

end
end OwfCommit.BranchCircuitCodec
