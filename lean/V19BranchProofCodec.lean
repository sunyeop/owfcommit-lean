import V19BranchProofState
import V19BranchProofData

/-! Translate the emitted row into the chronological branch register.
Framing keeps its retained target and the current point separately
accessible even when the sender transcript has variable length. -/
namespace OwfCommit.V19BranchProofCodec

open ClassicalInteraction
open V19StackProofCode (Word)
open V19FlowProofPlan (Plan)
open V19ResponderProofLocal (constant bind)
open V19ResponderProofLoop (loop atTick update inside done)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open V19TailProofCode (Point point cell payload)
open V19ResponderProofOption (encode byCode)
open V19CampaignProofNode (Row History tick next extend)
open V19CampaignProofBranch (Body run)
open V19RoutineProofCalc V19RoutineProofJoin
open V19RoutineProofGrowth (Poly const)
open V19RoutineProofSub (minus)
open V19RoutineProofMul (times)
open V19RoutineProofPredicate (natEq)
open V19RoutineProofSlice (take drop joinWords)
open V19RoutineProofScan (wrap project)
open V19RoutineProofFlush (fits_of_computes)
open V19RoutineProofRelease (literal)
open V19CircuitProofPacket (cat)
open V19ResponderProofData (Access Slots Serves)
open V19ResponderProofCompose (transform)
open V19EmitProofCodec (output)

open V19BranchProofState

variable {X : Type} {r n : X → ℕ} {u v prior : X → Word}
    {y : ∀ i, Bits (n i)} {q : X → Point}

theorem seed (input : Fits r u) (Y : Computes r u (fun i => List.ofFn (y i)))
    (Q : Computes r u (fun i => point (q i))) :
    Computes r u (fun i => encode record (initial [] (y i) (q i))) :=
  cat input (literal input [true,false]) (cat input (wrap input Y) Q)

theorem read (input : Fits r u) (N : Computes r u (digits n)) (V : Computes r u v) :
    Computes r u (fun i => List.ofFn (target (n i) (v i))) := by
  apply (take input (cat input V (V19RoutineProofBit.uniformBits input N false)) N).output
  exact fun _ => (target_list ..).symm

theorem project_pair {w : X → Word} (input : Fits r u)
    (P : Computes r u (fun i => joinWords (v i) (w i))) :
    Computes r u v ∧ Computes r u w := by
  obtain ⟨A,B⟩ := V19RoutineProofSlice.split (u := v) (v := w) (fits_of_computes P input)
  exact ⟨P.seq A,P.seq B⟩

theorem fields {z : ∀ i, Row Point (n i)} (input : Fits r u)
    (Z : Computes r u (fun i => V19EmitProofCodec.encode (z i))) :
    Computes r u (fun i => List.ofFn (z i).1 ++ [(z i).2.1]) ∧
    Computes r u (fun i => List.ofFn (Fin.tail (z i).2.2.2)) ∧
    Computes r u (fun i => point (z i).2.2.1) := by
  unfold V19EmitProofCodec.encode V19EmitProofCodec.coordinate at Z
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
  apply byCode (o := o) (e := fun _ => V19EmitProofCodec.encode) input O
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
end OwfCommit.V19BranchProofCodec
