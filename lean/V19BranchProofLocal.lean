import V19BranchProofScope

/-! A common slot width suffices for the entire triangular branch once
it covers the coordinate growth of the completed rows. The proof
uses only the observed physical outputs for the growth estimate. -/
namespace OwfCommit.V19BranchProofLocal

open ClassicalInteraction
open V19FlowProofPlan (Plan Bounded eval)
open V19ResponderProofLocal (constant bind eval_bind eval_map eval_constant
  bounded_bind_of_output bounded_constant)
open V19ResponderProofLink (Relation Live)
open V19HeavyParentInstrument (Program)
open V19PropagateProof (pull)
open V19ResponderProofEmbed (pull_constant pull_route)
open V19TailProofCode (Point point)
open V19CampaignProofNode (Row History tick next extend action later Nodes)
open V19CampaignProofBranch (Body run)
open V19BranchProofData (Reached)
open V19CHVIdealStrategy (branch)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

open V19BranchProofScope (Available following head continueWith reached)

structure Covers {Q : Type} {d D k : ℕ} (cost : Q → ℕ) (R : Relation d D) (N : Nodes Q d)
    (B : Body Q D k) (t m w pos z charge : ℕ) : Prop where
  all : Available R N m w pos
  row : ∀ j c, Reached m w pos j c → ∀ q, cost q ≤ z → ∀ b y,
    Bounded (B j c q b y) t ∧ Live R R id (B j c q b y) t (action N j c q b y) ∧
      ∀ h (v : Row Q c), (B j c q b y).output h = some v →
        cost v.2.2.1 ≤ cost q + charge

variable {Q : Type} {cost : Q → ℕ} {d D k t m w pos z charge : ℕ} {R : Relation d D}
    {N : Nodes Q d} {B : Body Q D k}

theorem Covers.tail (A : Covers cost R N B t (m+1) w pos z charge) :
    Covers cost R N B t m w (pos+1) z charge :=
  ⟨following A.all,fun i c h => A.row i c (V19BranchProofScope.tail h)⟩

theorem Covers.run (m w pos : ℕ) (A : Covers cost R N B t m w pos z charge)
    (s : Fin (m+1)) (y : Bits (w+m)) (q : Q) (size : cost q + m*charge ≤ z) :
    Bounded (run B t m w pos s y q) (m*t) ∧
    Live R R id (run B t m w pos s y q) (m*t) (branch N m w pos s y q) := by
  induction m generalizing pos q with
  | zero =>
    rw [V19CampaignProofBranch.run,V19CampaignProofNode.zero]
    exact ⟨bounded_constant _ _,V19ResponderProofLink.pure (f := id) ((),q)⟩
  | succ m ih =>
    rw [Nat.succ_mul] at size
    obtain ⟨bound,live,grow⟩ := A.row pos (w+m) (head ..) q (by omega) (tick s) y
    have small (h : List (Bits k)) (x : Bits (w+m)) (b : Bool) (u : Q)
        (v : Bits (w+m+1)) (eq : (B pos (w+m) q (tick s) y).output h = some (x,b,u,v)) :
        cost u + m*charge ≤ z := by
      have le : cost u ≤ cost q + charge := grow h _ eq
      omega
    rw [V19CampaignProofBranch.run,Nat.succ_mul,Nat.add_comm (m*t)]
    constructor
    · apply bounded_bind_of_output _ _ _ bound
      intro h _
      cases e : (B pos (w+m) q (tick s) y).output h with
      | none => exact bounded_constant _ _
      | some v =>
        rcases v with ⟨x,b,u,v⟩
        exact (ih (pos+1) A.tail (next s) (Fin.tail v) u (small h x b u v e)).1
    · intro E F e f rel
      rw [V19CampaignProofNode.step,eval_bind]
      apply reached live
      · rw [later,pull_constant,e]
      · exact (eval_constant _ _ _ _).trans f
      · rintro ⟨x,b,u,v⟩
        simp only [later,pull_route]
        apply continueWith A.tail.all (next s) (Fin.tail v) u
        · exact e
        · exact fun i => ⟨_,rel (extend x b i)⟩
      · rintro ⟨x,b,u,v⟩ ⟨h,_,eq⟩
        simp only [later,pull_route,eval_map]
        exact (ih (pos+1) A.tail (next s) (Fin.tail v) u (small h x b u v eq)).2
          _ _ e f (fun i => rel (extend x b i))

end
end OwfCommit.V19BranchProofLocal
