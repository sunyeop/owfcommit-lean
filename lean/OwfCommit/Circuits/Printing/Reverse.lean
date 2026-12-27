import OwfCommit.Circuits.Printing.Online

/-!
# Returning from basis-input circuits to online transducers

The new word is independent of the choice of private prefix. No special
clean-work hypothesis is needed for the native device. The proof
identifies the full matrix on each measured suffix before tracing it.
-/
namespace OwfCommit.PrintedCircuit.Static

open ClassicalInteraction
open CHVStartupWirePadding (pairBasis)
open CanonicalCircuit (Packet)
open FrontierCircuit (operator operator_eq)
open VerifierInputWalk (Steps)
open CircuitSimulatorSource (act)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 310000

variable {n p l m r : ℕ} {q : ℕ → ℕ}

namespace Family
variable (F : Family)

def extra (n p : ℕ) := F.data n-p + (n+F.work n)

theorem group (h : p ≤ F.data n) : p + F.extra n p = F.data n + (n+F.work n) :=
  (Nat.add_assoc _ _ _).symm.trans (congrArg (· + (n+F.work n)) (Nat.add_sub_of_le h))

def K (x : Bits n) (h : p ≤ F.data n) (b : Fin (2^F.extra n p)) : Operator (2^p) :=
  sector (F.group h) (operator (F.device n)) b
    (pairBasis (F.data n-p) _ (0,seed x (F.work n)))

theorem run_K (x : Bits n) (h : p ≤ F.data n) (ρ : JointOperator (2^p) r) :
    F.run x ρ = some (∑ b, act (F.K x h b) ρ) := by
  rw [Family.run,dite_eq_left h]
  rfl

end Family

theorem cast_packet (e : p+l = m) (w : Steps m) :
    (⟨m,w⟩ : Packet).code = (⟨p+l,move e.symm w⟩ : Packet).code := by
  subst m
  rfl

theorem cast_K (e : p+l = m) (w : Steps m) (b : Fin (2^l)) :
    (⟨l,move e.symm w⟩ : Flat p).K b = sector e (SimulatorCost.run w) b 0 := by
  subst m
  rfl

theorem reverse_K (B : CircuitStandardControl.Block q)
    (x : Bits n) (h : p ≤ q n) (b : Fin (2^((board B).extra n p))) :
    sector ((board B).group h) (SimulatorCost.run (B.online n x)) b 0 =
      (board B).K x h b := by
  ext i j : 1
  simp only [Family.K,sector,board,operator_eq]
  rw [← pair_zero (q n-p) (n+B.scratch n)]
  erw [blank_port h j,blank_port h j]
  exact load_entry B x _ _

def Reverse (F : Family) (W : Writer) : Prop :=
  ∀ v : Message, ∀ p (h : p ≤ F.data v.length),
    ∃ w : Steps (p + F.extra v.length p),
      W.output v = (⟨p + F.extra v.length p,w⟩ : Packet).code ∧
      ∀ b, (⟨F.extra v.length p,w⟩ : Flat p).K b = F.K v.get h b

theorem reverse (F : Family) (h : F.Uniform) : ∃ W, Reverse F W := by
  obtain ⟨B,e⟩ := reify F h
  suffices g : ∃ W, Reverse (board B) W from e ▸ g
  refine ⟨back B,fun v p a => ?_⟩
  let k := (board B).group a
  let w := B.online v.length v.get
  exact ⟨move k.symm w,cast_packet k w,fun b => (cast_K k w b).trans (reverse_K B v.get a b)⟩

theorem Reverse.joint {F : Family} {W : Writer} (h : Reverse F W)
    (v : Message) (e : p ≤ F.data v.length) (ρ : JointOperator (2^p) r) :
    (runAll p (W.output v)).map (fun I => I.branch () ρ) = F.apply v ρ := by
  obtain ⟨w,a,z⟩ := h v p e
  let U : Flat p := ⟨F.extra v.length p,w⟩
  have c : W.output v = U.packet.code := a
  rw [c,eval_packet,Family.apply,Family.run_K F v.get e]
  apply congrArg some
  exact Finset.sum_congr rfl fun b _ => congrArg (fun G => act G ρ) (z b)

end
end OwfCommit.PrintedCircuit.Static
