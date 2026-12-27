import OwfCommit.Arguments.Reduction.NPFixedPoint

/-! A satisfiable gate encoding has a true output and obeys every local truth table. -/
namespace OwfCommit.CircuitNP
open _root_.OwfCommit.Sat

variable {v : ℕ} (C : Circuit v) (s : Assignment v)

def addr (i : Fin (v+1)) (k : ℕ) (hk : k < 3) : Fin (clauses v) :=
  ⟨3*i.val+k,by unfold clauses; omega⟩

def resultAddr (v : ℕ) : Fin (clauses v) := ⟨3*(v+1),Nat.lt_succ_self _⟩

theorem at_addr (i : Fin (v+1)) (k : ℕ) (hk : k < 3) (z : Fin (v+1)) (b : Bool) :
    formula C z (addr i k hk) b = localClause C i k z b := by
  have h : (3*i.val+k)/3 = i.val := by omega
  have m : (3*i.val+k)%3 = k := by omega
  simp [formula,addr,h,m,i.isLt]

theorem at_output (z : Fin (v+1)) (b : Bool) :
    formula C z (resultAddr v) b = ((z == Fin.last v) && b) := by
  have eq : 3*(v+1)/3 = v+1 := by omega
  simp [formula,resultAddr,eq]

theorem hit_of_sat (h : Satisfies (formula C) s) (i : Fin (v+1)) (k : ℕ) (hk : k < 3) :
    hit C s i k := by
  obtain ⟨z,hz⟩ := h (addr i k hk)
  exact ⟨z,by rwa [at_addr] at hz⟩

theorem sat_iff : Satisfies (formula C) s ↔ step C s = s ∧ s (Fin.last v) = true := by
  constructor
  · intro h
    constructor
    · funext i
      exact (hits_iff C s i).mp ⟨hit_of_sat C s h i 0 (by decide),
        hit_of_sat C s h i 1 (by decide),hit_of_sat C s h i 2 (by decide)⟩
    · obtain ⟨z,hz⟩ := h (resultAddr v)
      rw [at_output,Bool.and_eq_true,beq_iff_eq] at hz
      exact hz.1 ▸ hz.2
  · rintro ⟨fix,out⟩ j
    by_cases h : j.val / 3 < v+1
    · let i : Fin (v+1) := ⟨j.val / 3,h⟩
      have H := (hits_iff C s i).mpr (congrFun fix i)
      have a : hit C s i (j.val % 3) := by
        have h3 := Nat.mod_lt j.val (show 0 < 3 by decide)
        interval_cases j.val % 3
        · exact H.1
        · exact H.2.1
        · exact H.2.2
      obtain ⟨z,hz⟩ := a
      exact ⟨z,by simpa only [formula,dite_eq_left h] using hz⟩
    · exact ⟨Fin.last v,by simp [formula,h,out]⟩

theorem sat_of_accept (h : accepts C s = true) : Satisfies (formula C) (run C s) :=
  (sat_iff C (run C s)).mpr ⟨run_fixed C s,h⟩

theorem accept_of_sat (h : Satisfies (formula C) s) : accepts C s = true := by
  obtain ⟨fix,out⟩ := (sat_iff C s).mp h
  rw [accepts,run_of_fixed C s fix,out]

end OwfCommit.CircuitNP
