import OwfCommit.Extraction.PivotCircuit.BanksAction

/-! Combining the ordinary and switched local readout laws. -/
namespace OwfCommit.PivotCircuitBanks

open ClassicalInteraction
open RecorderConstructionNode (Row carry)
open PivotCircuitBanksAction (row)
open ResponseSamplerLink (Live)
open EffectBound (pull)
open MeasuredProgramPlan (Plan eval)
open CHVFullSpaceNode (finishRow)
open RowSynthesisNode (rewind switch)
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

section LocalPlan

variable {d m w time : ℕ} {Q : Type}
  (P : Bits w → HeavyParentInstrument.Program (Option (Bool × Q)) d)
  (c : RowSynthesisCoin.Coin) (r : ℕ) (hr : 0 < r) (use : Bool) (y : Bits (w+1))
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
      (if use then record else ResponseSamplerLocal.map base (Option.map (carry y)))
      time (row P c r hr use y) := by
  intro U V hu hv hUV
  have e : U = V := by
    funext i
    cases i with
    | none => exact hu.trans hv.symm
    | some i => exact hUV i
  subst U
  cases use
  · simp only [row,Bool.false_eq_true,ite_false,ResponseSamplerEmbed.pull_route,
      ResponseSamplerLocal.eval_map]
    exact (ordinary (V ∘ Option.map (carry y)) hv).symm
  · exact (recorded V hv).symm

end LocalPlan

end
end OwfCommit.PivotCircuitBanks
