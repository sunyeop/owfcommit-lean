import V19PivotProofBanksAction

/-! Combining the ordinary and switched local readout laws. -/
namespace OwfCommit.V19PivotProofBanks

open ClassicalInteraction
open V19CampaignProofNode (Row carry)
open V19PivotProofBanksAction (row)
open V19ResponderProofLink (Live)
open V19PropagateProof (pull)
open V19FlowProofPlan (Plan eval)
open V19CHVFullSpaceNode (finishRow)
open V19EmitProofNode (rewind switch)
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

section LocalPlan

variable {d m w time : ℕ} {Q : Type}
  (P : Bits w → V19HeavyParentInstrument.Program (Option (Bool × Q)) d)
  (c : V19EmitProofCoin.Coin) (r : ℕ) (hr : 0 < r) (use : Bool) (y : Bits (w+1))
  (base : Plan (Option (Bits w × Bool × Q)) d m)
  (record : Plan (Option (Row Q w)) d m)

/-- Apply the two bare readout laws with the common memory unchanged.
On an ordinary row the current label must be carried through. -/
theorem run
    (ordinary : ∀ E : Option (Bits w × Bool × Q) → Operator d, E none = 0 →
      eval base time [] E = pull (finishRow P (rewind P c r y)) E)
    (recorded : ∀ E : Option (Row Q w) → Operator d, E none = 0 →
      eval record time [] E = pull (finishRow P (switch P c r hr)) E) :
    Live (fun U V => U = V) (fun U V => U = V) id
      (if use then record else V19ResponderProofLocal.map base (Option.map (carry y)))
      time (row P c r hr use y) := by
  intro U V hu hv hUV
  have e : U = V := by
    funext i
    cases i with
    | none => exact hu.trans hv.symm
    | some i => exact hUV i
  subst U
  cases use
  · simp only [row,Bool.false_eq_true,ite_false,V19ResponderProofEmbed.pull_route,
      V19ResponderProofLocal.eval_map]
    exact (ordinary (V ∘ Option.map (carry y)) hv).symm
  · exact (recorded V hv).symm

end LocalPlan

end
end OwfCommit.V19PivotProofBanks
