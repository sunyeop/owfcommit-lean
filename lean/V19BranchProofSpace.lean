import V19BranchProofState
import V19BranchProofData

/-! The packed prefix grows by one public row and one response bit.
The retained target is replaced on each round, so its contribution
stays within the same per-row budget. -/
namespace OwfCommit.V19BranchProofSpace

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
open V19BranchProofData (Rows Reached reached)
open V19HonestProofBits (len)

def charge (w m bound : ℕ) := 4*(w+m)+2+bound

section

variable {D k : ℕ} (B : Body Point D k) (t m w pos selector bound : ℕ)
  (grow : ∀ j c, Reached m w pos j c → ∀ q b y h (z : Row Point c),
    (B j c q b y).output h = some z → (point z.2.2.1).length ≤ (point q).length + bound)

include grow

theorem cost (i : ℕ) (hi : i < m) (o : State) (h : List (Bits k)) :
    (encode record ((step B m w pos selector i o).output h)).length ≤
      (encode record o).length + charge w m bound := by
  rcases o with _ | ⟨prior,a,q⟩
  · exact Nat.le_add_right _ _
  let c := w + (m-(i+1))
  let b := decide (selector-i=1)
  let y := target (c+1) a
  let z := (B (pos+i) c q b y).output h
  change (encode record (save prior z)).length ≤ _
  cases e : z with
  | none =>
    simp only [save,Option.map_none,encode,List.length_cons,List.length_nil]
    omega
  | some v =>
    have H := grow (pos+i) c (reached hi) q b y h v e
    simp only [save,Option.map_some,encode,record,List.length_cons,List.length_append,
      GraphWire.frame_length,List.length_ofFn,List.length_nil,charge]
    dsimp only [c] at *
    omega

theorem limit (o : State) (h : List (Bits k)) (i : ℕ) (hi : i ≤ m) :
    (encode record (atTick o t (step B m w pos selector) h i)).length ≤
      (encode record o).length + i * charge w m bound := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [update,Nat.succ_mul,← Nat.add_assoc]
    exact (cost B m w pos selector bound grow i hi _ _).trans
      (Nat.add_le_add_right (ih (by omega)) _)

end

variable {X : Type} {r D k t m w pos : X → ℕ} {u : X → Word}
    {B : ∀ x, Body Point (D x) (k x)}

theorem bound (A : Rows r u B t m w pos)
    (input : Fits r u) (M : Computes r u (digits m)) (W : Computes r u (digits w))
    (selector : X → ℕ) (o : X → State) (seed : Computes r u (fun x => encode record (o x))) :
    ∃ z : X → ℕ, Poly r z ∧ ∀ x i (h : List (Bits (k x))), i < m x →
      (encode record (atTick (o x) (t x) (step (B x) (m x) (w x) (pos x) (selector x)) h i)).length ≤ z x := by
  obtain ⟨cap,C,grow⟩ := A.growth
  have n := size input M
  have cost : Poly r (fun x => charge (w x) (m x) (cap x)) :=
    (((const r 4).mul ((size input W).add n)).add (const r 2)).add C
  refine ⟨_,(size input (len input seed)).add (n.mul cost),?_⟩
  intro x i h hi
  exact (limit (B x) (t x) _ _ _ (selector x) (cap x) (grow x) (o x) h i hi.le).trans
    (Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ hi.le))

end
end OwfCommit.V19BranchProofSpace
