import OwfCommit.Simulation.Coherent.Report

/-! The final register stores a verdict, a fixed public header and clock,
the entire fair draw, and every padded fine outcome. Equal labels therefore
identify both the draw and its history, including zero-width slots. -/
namespace OwfCommit.SimulationBranchLayoutLabel

open FiniteGateSet (basis)
open UniformWordMachine (Machine)
open CoherentSimulationShape (Setup workspace input traceWord trace_length bits of_bits)
open CoherentSimulationReport (answer)
open RoundSchedulePlan (Plan bytes)

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

private theorem bytes_injective {k : ℕ} {s t : List (Bits k)}
    (len : s.length = t.length) (eq : bytes s = bytes t) : s = t := by
  induction s generalizing t with
  | nil => exact (List.eq_nil_of_length_eq_zero len.symm).symm
  | cons a s ih =>
    cases t with
    | nil => simp at len
    | cons b t =>
      change List.ofFn a ++ bytes s = List.ofFn b ++ bytes t at eq
      obtain ⟨head,tail⟩ := List.append_inj eq (by simp)
      exact congrArg₂ List.cons (List.ofFn_injective head) (ih (Nat.succ.inj len) tail)

variable {d : ℕ} (B : Setup) (M : Machine) (P : Bits B.c → Plan d B.k)

/-- The actual output workspace index, in canonical binary order. -/
def label (x : Bits B.c) (h : List (Bits B.k)) : Fin (2^workspace B M) :=
  let a := (P x).accept h
  basis (workspace B M) (bits (workspace B M) (traceWord B M a x B.t h (answer B a)))

theorem flag (x : Bits B.c) (h : List (Bits B.k)) (pos : 0 < workspace B M) :
    (PermutationDecoder.binary (workspace B M)).symm (label B M P x h) ⟨0,pos⟩ =
      (P x).accept h := by
  rw [← NPFastBinary.binary_eq]
  simp only [label,basis,Equiv.symm_apply_apply]
  rfl

private theorem same_trace (x y : Bits B.c) (h g : List (Bits B.k))
    (hh : h.length = B.t) (hg : g.length = B.t) (a b : Bool)
    (eq : traceWord B M a x B.t h (answer B a) = traceWord B M b y B.t g (answer B b)) :
    x = y ∧ h = g := by
  obtain ⟨rfl,records⟩ := List.cons.inj eq
  simp only [List.append_cancel_right_eq,input,hh,hg] at records
  obtain ⟨front,tail⟩ := List.append_inj records (by simp)
  rw [List.append_cancel_left_eq] at front
  exact ⟨List.ofFn_injective front,bytes_injective (hh.trans hg.symm) tail⟩

theorem injective (x y : Bits B.c) (h g : List (Bits B.k))
    (hh : h.length = B.t) (hg : g.length = B.t)
    (eq : label B M P x h = label B M P y g) : x = y ∧ h = g := by
  have raw := congrArg List.ofFn ((basis (workspace B M)).injective eq)
  rw [of_bits (trace_length B M _ le_rfl x hh.le _),
    of_bits (trace_length B M _ le_rfl y hg.le _)] at raw
  exact same_trace B M x y h g hh hg _ _ raw

end
end OwfCommit.SimulationBranchLayoutLabel
