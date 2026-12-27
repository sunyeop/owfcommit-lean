import OwfCommit.Arguments.Reduction.NPTruth

/-! The public formula is satisfiable precisely on yes instances. The
assignment for a genuine witness is obtained by evaluating the verifier. -/
namespace OwfCommit.CircuitNP
open ArgumentReduction _root_.OwfCommit.Sat

theorem seed_take {v k : ℕ} (w : Message) (hw : w.length < k) (hk : k ≤ v+1) :
    (List.ofFn (seed v w)).take k =
      w ++ (true :: List.replicate (k-w.length-1) false) := by
  apply List.ext_getElem
  · simp only [List.length_take,List.length_ofFn,List.length_append,List.length_cons,
      List.length_replicate]
    omega
  · intro i hi hj
    rw [List.getElem_take,List.getElem_ofFn]
    simp only [seed]
    by_cases a : i < w.length
    · rw [List.getElem_append_left a,List.getElem?_eq_getElem a]
      rfl
    · rw [List.getElem_append_right (by omega),List.getElem?_eq_none (by omega)]
      by_cases h : i = w.length
      · subst i
        simp
      · obtain ⟨t,he⟩ : ∃ t, i-w.length = t+1 := ⟨i-w.length-1,by omega⟩
        simp [he,h]

theorem decode_seed {v k : ℕ} (w : Message) (hw : w.length < k) (hk : k ≤ v+1) :
    decode ((List.ofFn (seed v w)).take k) = w := by
  rw [seed_take w hw hk]
  simp [decode,List.append_assoc]

variable {R : Relation} (D : Verifier R)

theorem assign_sat (x w : Message) (h : R x w) :
    Satisfies (formula (D.circuit x)) (assign (D.circuit x) w) := by
  apply sat_of_accept
  apply (D.correct x _).mpr
  rw [decode_seed w (D.balanced x w h) ((D.circuit x).bound.trans (Nat.le_succ _))]
  exact h

theorem sat_has (x : Message) {s : Assignment (D.size x)}
    (h : Satisfies (formula (D.circuit x)) s) : HasWitness R x :=
  ⟨_,(D.correct x s).mp (accept_of_sat _ _ h)⟩

theorem exists_assignment (x : Message) :
    (∃ s, Satisfies (formula (D.circuit x)) s) ↔ HasWitness R x := by
  constructor
  · rintro ⟨s,h⟩
    exact sat_has D x h
  · rintro ⟨w,h⟩
    exact ⟨_,assign_sat D x w h⟩

end OwfCommit.CircuitNP
