import OwfCommit.Circuits.GateLists.RoutingUniformShift
import OwfCommit.Circuits.Interactions.Exchange
import OwfCommit.Circuits.Simulation.Born
import OwfCommit.Circuits.Simulation.SimulatorPadding

/-!
# Executing a physical word on a suffix of the register

Keep the leading wires as spectators. Their two basis labels must
agree, even for a matrix with off-diagonal entries on the suffix.
-/
namespace OwfCommit.PrintedCircuit

open CHVStartupWirePadding (pairBasis pairBasis_apply)
open FiniteGateSet (basis)
open VerifierInputWalk (Steps)
open CircuitExchange (shift)
open CircuitWiring (rename run_rename)
open SimulatorCost (run)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

def later (l : ℕ) {q : ℕ} (c : Steps q) : Steps (l+q) :=
  rename (shift (l+q) l q le_rfl) c

private theorem suffix {l q : ℕ} (a : Bits l) (u : Bits q) :
    Fin.append a u ∘ shift (l+q) l q le_rfl = u := by
  funext j
  exact Fin.append_right a u j

private theorem prior {l q : ℕ} (a b : Bits l) (u v : Bits q) :
    (∀ i, i ∉ Set.range (shift (l+q) l q le_rfl) → Fin.append a u i = Fin.append b v i) ↔
      a = b := by
  constructor
  · intro h
    funext i
    have ne : Fin.castAdd q i ∉ Set.range (shift (l+q) l q le_rfl) := by
      rintro ⟨j,e⟩
      have eq : l+j.val = i.val := congrArg Fin.val e
      omega
    simpa only [Fin.append_left] using h _ ne
  · rintro rfl i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · intro _
      simp only [Fin.append_left]
    · intro no
      exact (no ⟨j,rfl⟩).elim

theorem later_entry {l q : ℕ} (c : Steps q)
    (i j : Fin (2^l)) (a b : Fin (2^q)) :
    run (later l c) (pairBasis l q (i,a)) (pairBasis l q (j,b)) =
      if i = j then run c a b else 0 := by
  rw [later,pairBasis_apply,pairBasis_apply,run_rename]
  simp only [prior,suffix,Equiv.apply_symm_apply,Equiv.apply_eq_iff_eq]

theorem pair_val {p w : ℕ} (i : Fin (2^p)) (j : Fin (2^w)) :
    (pairBasis p w (i,j)).val = i.val * 2^w + j.val := by
  rw [pairBasis_apply]
  change (NPFastBinary.binary (p+w) (Fin.append
    ((NPFastBinary.binary p).symm i) ((NPFastBinary.binary w).symm j))).val = _
  rw [CanonicalFlagCoordinates.basis_append_val]
  simp [CanonicalFlagCoordinates.basis]

theorem pair_zero (p w : ℕ) : pairBasis p w (0,0) = 0 := by
  apply Fin.ext
  simp only [pair_val,Fin.val_zero,zero_mul,zero_add]

end OwfCommit.PrintedCircuit
