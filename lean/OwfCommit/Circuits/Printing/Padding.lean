import OwfCommit.Circuits.Printing.Trace
import OwfCommit.Circuits.Printing.Envelope

/-!
# Exact execution of a variable-width packet inside a larger port
-/
namespace OwfCommit.PrintedCircuit.Static

open ClassicalInteraction
open CHVStartupWirePadding (pairBasis padWord run_pad_entry)
open CanonicalCircuit (Packet)
open FrontierCircuit (operator operator_eq)
open VerifierInputWalk (Steps)
open SimulatorCost (run)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 230000

variable {p l a q r : ℕ}

theorem same_width (h : p+l = q) (e : p+a = q) (U : Operator (2^q))
    (ρ : JointOperator (2^p) r) :
    reduce h U 0 ρ = reduce e U 0 ρ := by
  obtain rfl : l = a := Nat.add_left_cancel (h.trans e.symm)
  rfl

theorem padded (w : Steps (p+l)) (h : p+l+a = q) (e : p ≤ q)
    (ρ : JointOperator (2^p) r) :
    reduce (Nat.add_sub_of_le e) (SimulatorCost.run (move h (padWord a w))) 0 ρ =
      reduce rfl (SimulatorCost.run w) (0 : Fin (2^l)) ρ := by
  have f : p+(l+a) = q := (Nat.add_assoc _ _ _).symm.trans h
  rw [same_width _ f,← pair_zero l a]
  refine reduce_more f rfl h _ (SimulatorCost.run w) _ ?_ _ _
  intro i j v
  simp only [port,move_entry,run_pad_entry,Fin.cast_refl,id_eq]

theorem extended (w : Steps (p+l)) (le : p+l ≤ q) (e : p ≤ q)
    (ρ : JointOperator (2^p) r) :
    reduce (Nat.add_sub_of_le e) (SimulatorCost.run (extend q ⟨p+l,w⟩)) 0 ρ =
      (channel p l (FrontierCircuit.interpret w)).branch () ρ := by
  rw [← reduce_channel,operator_eq]
  dsimp only [extend]
  rw [dite_eq_left le]
  exact padded w _ e ρ

theorem packet (U : Flat p) (le : U.packet.width ≤ q) (e : p ≤ q)
    (ρ : JointOperator (2^p) r) :
    reduce (Nat.add_sub_of_le e) (SimulatorCost.run (fill q U.packet.code)) 0 ρ = U.apply ρ := by
  rw [fill_code]
  change reduce _ (SimulatorCost.run (extend q ⟨p+U.extra,U.word⟩)) _ ρ = _
  rw [extended U.word le e,channel_apply]
  rfl

end
end OwfCommit.PrintedCircuit.Static
