import OwfCommit.Circuits.Printing.Reverse

/-!
# Read a prefix of the measured environment

Grouping a suffix into an observed prefix and a residual environment
only reindexes the physical rows. The unused input wires in either
group start in the zero state. No condition on the circuit is needed.
-/
namespace OwfCommit.PrintedCircuit.Static.Family

open ClassicalInteraction
open CHVStartupWirePadding (pairBasis)
open FiniteGateSet (basis)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

variable {n p m l : ℕ} (F : Family) (e : p+l=m) (h : m ≤ F.data n)
include e h

theorem reduced : p ≤ F.data n := by omega

theorem width : l + F.extra n m = F.extra n p := by unfold extra; omega

def rows (e : p+l=m) (h : m ≤ F.data n) : Fin (2^l) × Fin (2^(F.extra n m)) ≃ Fin (2^F.extra n p) :=
  (pairBasis l (F.extra n m)).trans (finCongr (congrArg (fun a : ℕ => 2^a) (F.width e h)))

theorem rows_val (b : Fin (2^l)) (z : Fin (2^F.extra n m)) :
    (F.rows e h (b,z)).val = b.val * 2^F.extra n m + z.val :=
  pair_val b z

theorem port_rows (i : Fin (2^p)) (b : Fin (2^l)) (z : Fin (2^F.extra n m)) :
    port (F.group (F.reduced e h)) i (F.rows e h (b,z)) =
      port (F.group h) (port e i b) z := by
  apply Fin.ext
  simp only [port,Fin.val_cast,pair_val,rows_val,← F.width e h,pow_add]
  ring

theorem rows_input (x : Bits n) :
    F.rows e h (0,pairBasis (F.data n-m) _ (0,seed x (F.work n))) =
      pairBasis (F.data n-p) _ (0,seed x (F.work n)) := by
  apply Fin.ext
  simp only [rows_val,pair_val,Fin.val_zero,Nat.zero_mul,Nat.zero_add]

theorem K_rows (x : Bits n) (b : Fin (2^l)) (z : Fin (2^F.extra n m)) (i j : Fin (2^p)) :
    F.K x (F.reduced e h) (F.rows e h (b,z)) i j =
      F.K x h z (port e i b) (port e j 0) := by
  simp only [K,sector]
  rw [← F.rows_input e h x,F.port_rows e h,F.port_rows e h]

theorem bits_rows (b : Fin (2^l)) (z : Fin (2^F.extra n m)) :
    List.ofFn ((basis _).symm (F.rows e h (b,z))) =
      List.ofFn ((basis _).symm b) ++ List.ofFn ((basis _).symm z) := by
  have cast_bits {a b : ℕ} (d : a = b) (i : Fin (2^a)) :
      List.ofFn ((basis b).symm (Fin.cast (congrArg (fun k : ℕ => 2^k) d) i)) =
        List.ofFn ((basis a).symm i) := by subst b; rfl
  change List.ofFn ((basis _).symm (Fin.cast (congrArg (fun k : ℕ => 2^k) (F.width e h)) (pairBasis _ _ (b,z)))) = _
  rw [cast_bits (F.width e h),CHVStartupWirePadding.pairBasis_apply,
    Equiv.symm_apply_apply,List.ofFn_fin_append]

end
end OwfCommit.PrintedCircuit.Static.Family
