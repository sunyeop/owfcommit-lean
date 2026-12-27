import OwfCommit.Arguments.SAT.Base

/-! A walk fixes a direction for each row. At a clause position, the two
ends of a row segment cannot both point toward the check, since their
only remaining neighbor would have to be shared. The same argument for
the reverse permutation rules out both ends pointing away. -/
namespace OwfCommit.Sat
namespace Sound

open Vertex

variable {v c : ℕ} {F : Formula v c}

private def prior (i : Fin (v+1)) (j : Fin (c+1)) : Vertex v c :=
  Fin.cases (.left i) (fun k => .b i k) j

private def next (i : Fin (v+1)) (j : Fin (c+1)) : Vertex v c :=
  Fin.lastCases (.right i) (fun k => .a i k) j

@[simp] private theorem prior_succ (i : Fin (v+1)) (j : Fin c) :
    prior i j.succ = .b i j := by simp [prior]

@[simp] private theorem next_cast (i : Fin (v+1)) (j : Fin c) :
    next i j.castSucc = .a i j := by simp [next]

private theorem incoming {i : Fin (v+1)} {j : Fin (c+1)} {x : Vertex v c}
    (e : Arc F x (.buf i j)) : x = prior i j ∨ x = next i j := by
  cases e <;> simp [prior, next]

private theorem outgoing {i : Fin (v+1)} {j : Fin (c+1)} {x : Vertex v c}
    (e : Arc F (.buf i j) x) : x = prior i j ∨ x = next i j := by
  cases e <;> simp [prior, next]

private def Forward (W : Walk F) (i : Fin (v+1)) (j : Fin (c+1)) : Prop :=
  W.step (.buf i j) = next i j

private theorem noReturn {α : Type} {p : Equiv.Perm α} (h : ∀ x, p (p x) ≠ x)
    {x y : α} (hx : p x = y) (hy : p y = x) : False :=
  h x ((congrArg p hx).trans hy)

private theorem forwards (W : Walk F) (i : Fin (v+1)) (j : Fin (c+1))
    (h : Forward W i j) : W.step (prior i j) = .buf i j := by
  obtain ⟨x, hx⟩ := W.step.surjective (.buf i j)
  have arc := W.edge x
  rw [hx] at arc
  rcases incoming arc with rfl | rfl
  · exact hx
  · exact (noReturn W.distinct h hx).elim

private theorem backwards (W : Walk F) (i : Fin (v+1)) (j : Fin (c+1))
    (h : ¬ Forward W i j) :
    W.step (.buf i j) = prior i j ∧ W.step (next i j) = .buf i j := by
  have go := (outgoing (W.edge (.buf i j))).resolve_right h
  refine ⟨go, ?_⟩
  obtain ⟨x, hx⟩ := W.step.surjective (.buf i j)
  have arc := W.edge x
  rw [hx] at arc
  rcases incoming arc with rfl | rfl
  · exact (noReturn W.distinct go hx).elim
  · exact hx

private theorem adjacentA {i : Fin (v+1)} {j : Fin c} {x : Vertex v c}
    (e : Arc F (.a i j) x ∨ Arc F x (.a i j)) :
    x = .buf i j.castSucc ∨ x = .b i j ∨ x = .check j := by
  rcases e with e | e <;> cases e <;> simp

private theorem adjacentB {i : Fin (v+1)} {j : Fin c} {x : Vertex v c}
    (e : Arc F (.b i j) x ∨ Arc F x (.b i j)) :
    x = .buf i j.succ ∨ x = .a i j ∨ x = .check j := by
  rcases e with e | e <;> cases e <;> simp

/-- Both buffers pointing into the slot would force the two internal
vertices to use the very same check as their next vertex. -/
private theorem clash (p : Equiv.Perm (Vertex v c)) (different : ∀ x, p (p x) ≠ x)
    (edge : ∀ x, Arc F x (p x) ∨ Arc F (p x) x) (i : Fin (v+1)) (j : Fin c)
    (ha : p (.buf i j.castSucc) = .a i j) (hb : p (.buf i j.succ) = .b i j) : False := by
  have ac : p (.a i j) = .check j := by
    rcases adjacentA (edge (.a i j)) with h | h | h
    · exact (noReturn different ha h).elim
    · cases p.injective (h.trans hb.symm)
    · exact h
  have bc : p (.b i j) = .check j := by
    rcases adjacentB (edge (.b i j)) with h | h | h
    · exact (noReturn different hb h).elim
    · cases p.injective (h.trans ha.symm)
    · exact h
  cases p.injective (ac.trans bc.symm)

private theorem consecutive (W : Walk F) (i : Fin (v+1)) (j : Fin c) :
    Forward W i j.castSucc ↔ Forward W i j.succ := by
  constructor
  · intro h
    by_contra h'
    apply clash (F := F) W.step W.distinct (fun x => Or.inl (W.edge x)) i j
    · simpa [Forward] using h
    · simpa using (backwards W i j.succ h').1
  · intro h
    by_contra h'
    apply clash (F := F) W.step.symm _ _ i j
    · exact W.step.symm_apply_eq.mpr (by
        simpa using (backwards W i j.castSucc h').2.symm)
    · exact W.step.symm_apply_eq.mpr (by simpa using (forwards W i j.succ h).symm)
    · intro x e
      apply W.distinct x
      simpa using (congrArg W.step (congrArg W.step e)).symm
    · intro x
      exact Or.inr (by simpa using W.edge (W.step.symm x))

private theorem uniform (W : Walk F) (i : Fin (v+1)) (j : Fin (c+1)) :
    Forward W i 0 ↔ Forward W i j := by
  induction j using Fin.induction with
  | zero => rfl
  | succ j ih => exact ih.trans (consecutive W i j)

private theorem checked (W : Walk F) (j : Fin c) :
    ∃ i, (W.step (.a i j) = .check j ∧ F i j true = true) ∨
      (W.step (.b i j) = .check j ∧ F i j false = true) := by
  obtain ⟨x, hx⟩ := W.step.surjective (.check j)
  have arc := W.edge x
  rw [hx] at arc
  cases arc
  · exact ⟨_, Or.inl ⟨hx, by assumption⟩⟩
  · exact ⟨_, Or.inr ⟨hx, by assumption⟩⟩

end Sound

open Sound

/-- Every clause is entered from a row whose orientation makes the
corresponding literal true. -/
theorem sound {v c : ℕ} {F : Formula v c} (W : Walk F) : ∃ s, Satisfies F s := by
  classical
  refine ⟨fun i => if Forward W i 0 then true else false, ?_⟩
  intro j
  obtain ⟨i, h | h⟩ := checked W j
  · have go : Forward W i 0 := by
      by_contra hg
      have lose := (backwards W i j.castSucc (mt (uniform W i j.castSucc).mpr hg)).2
      rw [next_cast, h.1] at lose
      cases lose
    exact ⟨i, by simpa [go] using h.2⟩
  · have go : ¬ Forward W i 0 := by
      intro hg
      have lose := forwards W i j.succ ((uniform W i j.succ).mp hg)
      rw [prior_succ, h.1] at lose
      cases lose
    exact ⟨i, by simpa [go] using h.2⟩

end OwfCommit.Sat
