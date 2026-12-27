import OwfCommit.Circuits.Printing.Padding
import OwfCommit.Circuits.Printing.Action

/-!
# Exact length-uniform compilation of a circuit transducer

The transducer is evaluated on the classical word. Its output, including
the width, can depend on every bit of that word. A single generated
circuit for each length suffices for all well-formed outputs, every
choice of data prefix, and arbitrary joint inputs on that prefix.
-/
namespace OwfCommit.PrintedCircuit.Static

open ClassicalInteraction
open CanonicalCircuit (Packet readCircuit)
open FrontierCircuit (operator)
open Cslib.Quantum (Circuit)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

variable (W : Writer) (F : Family)

structure Implements : Prop where
  uniform : F.Uniform
  port : ∀ v, (W.output v).length ≤ F.data v.length
  exact : ∀ (v : Message) {p : ℕ} (U : Flat p), W.output v = U.packet.code →
    ∀ {r} (ρ : JointOperator (2^p) r), F.apply v ρ = some (U.apply ρ)

theorem compile : ∃ F : Family, Implements W F := by
  obtain ⟨c,k,h⟩ := W.bound
  obtain ⟨B,g,_⟩ := CircuitStandardControl.compile (generated W h)
  refine ⟨board B,board_uniform B,h,?_⟩
  intro v p U e r ρ
  have fit : U.packet.width ≤ c*(v.length+1)^k := by
    have s := U.packet.size
    have b : (W.output v).length ≤ c*(v.length+1)^k := h v
    rw [e] at b
    omega
  have eq : p ≤ c*(v.length+1)^k :=
    (Nat.le_add_right p U.extra).trans fit
  rw [Family.apply,run_eq g v.get eq]
  simp only [online,List.ofFn_get,e,packet U fit eq]

variable {W F}

theorem Implements.native (h : Implements W F) (v : Message)
    {p l : ℕ} (C : Circuit (p+l)) (e : readCircuit (W.output v) = some ⟨p+l,C⟩)
    {r : ℕ} (ρ : JointOperator (2^p) r) :
    F.apply v ρ = some ((channel p l C).branch () ρ) := by
  obtain ⟨⟨q,w⟩,a,b⟩ := CanonicalCircuit.readCircuit_iff.mp e
  rw [Packet.placed,Packet.circuit_eq] at b
  dsimp only at b
  cases b
  rw [h.exact v (⟨l,w⟩ : Flat p) a,channel_apply (⟨l,w⟩ : Flat p)]
  rfl

end
end OwfCommit.PrintedCircuit.Static
