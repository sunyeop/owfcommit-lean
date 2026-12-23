import V19SZKPhaseGates

/-! The exact ancilla-free multi-controlled phase. A borrowed wire used
inside a conjugation is returned to its input, including when dirty. -/
namespace OwfCommit.V19SZKPhaseReflection

open ClassicalInteraction Matrix SimulatorCost V19SZKPhaseColumns V19SZKPhaseAngles
open V19SZKPhaseToggle V19SZKPhaseGates
open scoped Classical
noncomputable section

private theorem swap_noDup {α : Type} {a b : α} {l : List α}
    (h : (a :: b :: l).Nodup) : (b :: a :: l).Nodup := by
  simpa [List.nodup_cons, List.mem_cons, eq_comm, and_assoc, and_left_comm, and_comm] using h

private theorem drop_second {α : Type} {a b : α} {l : List α}
    (h : (a :: b :: l).Nodup) : (a :: l).Nodup := by
  simp only [List.nodup_cons, List.mem_cons, not_or] at h ⊢
  exact ⟨h.1.2, h.2.2⟩

private theorem all_update {α : Type} [DecidableEq α] (l : List α) (a : α) (x : α → Bool)
    (v : Bool) (h : a ∉ l) : l.all (Function.update x a v) = l.all x := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.mem_cons, not_or] at h
    simp [Function.update_of_ne (Ne.symm h.1), ih h.2]

/-- Rotate exactly when the target and every listed control are true.
The recursive phase has half the angle. Each of the two reversible
conjugations can borrow the phase target in an arbitrary state. -/
def controlled {m : ℕ} (target : Fin m) :
    (controls : List (Fin m)) → (target :: controls).Nodup → ℕ → List (Command m)
  | [], _, k => [phase k [target] (by simp)]
  | b :: l, h, k =>
      let t := (borrowed l b target (swap_noDup h)).map flip
      [phase (k+1) [b,target] (by simp)] ++ t ++
        [phase (k+1) [b,target] (by simp) true] ++ t ++
        controlled target l (drop_second h) (k+1)

theorem controlled_correct {m : ℕ} (target : Fin m) (controls : List (Fin m))
    (h : (target :: controls).Nodup) (k : ℕ) (x : Bits m) :
    evaluate (controlled target controls h k) x =
      (x, if controls.all x && x target then angle k else 1) := by
  induction controls generalizing k x with
  | nil => simp [controlled]
  | cons b l ih =>
    have tb : target ≠ b := fun eq => (List.nodup_cons.mp h).1 (eq ▸ List.mem_cons_self)
    have bl : b ∉ l := (List.nodup_cons.mp (List.nodup_cons.mp h).2).1
    let a := l.all x
    let x' := V19SZKPhaseToggle.update l b x
    have xt : x' target = x target := update_other l b x tb
    have xb : x' b = xor (x b) a := update_at l b x
    have xall : l.all x' = a := all_update l b x _ bl
    have back : V19SZKPhaseToggle.update l b x' = x := by
      change Function.update x' b (xor (x' b) (l.all x')) = x
      rw [xb, xall]
      have bit : xor (xor (x b) a) a = x b := by cases x b <;> cases a <;> decide
      simp [x', V19SZKPhaseToggle.update, bit, a]
    have hit := switch_identity (x b) a (angle (k+1)) (angle_unit (k+1))
    rw [angle_square] at hit
    simp only [controlled, evaluate_append, evaluate_singleton, act_phase, evaluate_flips,
      borrowed_correct]
    rw [show V19SZKPhaseToggle.update l b x = x' from rfl, back, ih]
    cases v : x target
    · simp [List.all_cons, xt, v]
    · simp only [List.all_cons, List.all_nil, Bool.and_true, xt, xb, v,
        Bool.false_eq_true, ↓reduceIte, one_mul, Prod.mk.injEq, true_and]
      simpa only [a, Bool.and_comm (x b) (l.all x), mul_assoc] using hit

theorem controlled_length {m : ℕ} (target : Fin m) (l : List (Fin m))
    (h : (target :: l).Nodup) (k : ℕ) :
    (controlled target l h k).length ≤ 4 * (l.length+1)^4 := by
  induction l generalizing k with
  | nil => simp [controlled]
  | cons b l ih =>
    simp only [controlled, List.length_cons, List.length_nil, List.length_append, List.length_map]
    have step := borrowed_length_le l b target (swap_noDup h)
    specialize ih (drop_second h) (k+1)
    have incr : 2 + 2 * (l.length+1)^3 + 4 * (l.length+1)^4 ≤ 4 * (l.length+1+1)^4 := by
      have pos : 0 ≤ l.length := Nat.zero_le _
      nlinarith
    omega

theorem controlled_level_le {m : ℕ} (target : Fin m) (l : List (Fin m))
    (h : (target :: l).Nodup) (k : ℕ) (i : Command m) (hi : i ∈ controlled target l h k) :
    i.level ≤ k + l.length := by
  induction l generalizing k with
  | nil =>
    have eq : i = phase k [target] (by simp) := by simpa [controlled] using hi
    subst i
    simp [phase, Command.level]
  | cons b l ih =>
    simp only [controlled, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hi
    rcases hi with (((eq | ⟨g,_,rfl⟩) | eq) | ⟨g,_,rfl⟩) | tail
    · subst i
      simp [phase, Command.level]
    · simp [V19SZKPhaseGates.flip, Command.level]
    · subst i
      simp [phase, Command.level]
    · simp [V19SZKPhaseGates.flip, Command.level]
    · have rest := ih (drop_second h) (k+1) tail
      simp only [List.length_cons]
      omega

def mark {m : ℕ} (bit : Fin m) : List (Command m) := [phase 0 [bit] (by simp)]

@[simp] theorem mark_correct {m : ℕ} (bit : Fin m) (x : Bits m) :
    evaluate (mark bit) x = (x, if x bit then Complex.I else 1) := by
  simp [mark, angle_zero]

@[simp] theorem mark_length {m : ℕ} (bit : Fin m) : (mark bit).length = 1 := rfl

private def notGate {m : ℕ} (i : Fin m) : Toggle (Fin m) where
  controls := []
  target := i
  arity := by simp
  distinct := by simp

private theorem not_all_aux {α : Type} [DecidableEq α] (g : α → Toggle α)
    (hg : ∀ i x, (g i).apply x = Function.update x i (!(x i)))
    (l : List α) (nodup : l.Nodup) (x : α → Bool) (i : α) :
    execute (l.map g) x i = if i ∈ l then !(x i) else x i := by
  induction l generalizing x with
  | nil => simp [execute]
  | cons j l ih =>
    change execute (l.map g) ((g j).apply x) i = _
    rw [hg, ih nodup.of_cons]
    by_cases eq : i = j
    · subst i
      simp [(List.nodup_cons.mp nodup).1]
    · simp [eq, List.mem_cons]

private def notAll (m : ℕ) : List (Command m) := ((List.finRange m).map notGate).map flip

private theorem notAll_correct {m : ℕ} (x : Bits m) : evaluate (notAll m) x = (fun i => !(x i),1) := by
  simp only [notAll, evaluate_flips, Prod.mk.injEq, and_true]
  funext i
  have gate (j : Fin m) (y : Bits m) : (notGate j).apply y = Function.update y j (!(y j)) := by
    simp [notGate, Toggle.apply, V19SZKPhaseToggle.update]
  simpa using not_all_aux notGate gate (List.finRange m) (List.nodup_finRange _) x i

/-- The blank mark: complement the work bits, apply the all-one mark,
then restore every bit. No private or auxiliary wire is a control. -/
def blank (m : ℕ) : List (Command (m+1)) :=
  let l := (List.finRange m).map Fin.succ
  have h : ((0 : Fin (m+1)) :: l).Nodup := by simpa [l, ← List.finRange_succ] using List.nodup_finRange (m+1)
  notAll (m+1) ++ controlled 0 l h 0 ++ notAll (m+1)

theorem blank_correct (m : ℕ) (x : Bits (m+1)) :
    evaluate (blank m) x = (x, if x = (fun _ => false) then Complex.I else 1) := by
  have check : (((List.finRange m).map Fin.succ).all (fun i => !(x i)) && !(x 0)) = true ↔
      x = (fun _ => false) := by
    rw [Bool.and_eq_true, List.all_eq_true]
    constructor
    · rintro ⟨hs,h0⟩
      funext i
      refine Fin.cases ?_ (fun k => ?_) i
      · simpa using h0
      · simpa using hs k.succ (List.mem_map.mpr ⟨k, by simp, rfl⟩)
    · rintro rfl
      simp
  simp only [blank, evaluate_append, notAll_correct, controlled_correct, angle_zero, mul_one,
    one_mul, Bool.not_not]
  rw [if_congr check rfl rfl]

theorem blank_length (m : ℕ) : (blank m).length ≤ 6 * (m+1)^4 := by
  have h : 2*(m+1) + 4*(m+1)^4 ≤ 6*(m+1)^4 := by
    have hm : m + 1 ≤ (m+1)^4 := by
      exact Nat.le_pow (by decide : 0 < 4)
    omega
  simp only [blank, notAll, List.length_append, List.length_map, List.length_finRange]
  have len := controlled_length (0 : Fin (m+1)) ((List.finRange m).map Fin.succ)
    (by rw [← List.finRange_succ]; exact List.nodup_finRange _) 0
  simp only [List.length_map, List.length_finRange] at len
  omega

theorem blank_level_le (m : ℕ) (i : Command (m+1)) (hi : i ∈ blank m) : i.level ≤ m := by
  simp only [blank, notAll, List.mem_append, List.mem_map] at hi
  rcases hi with (⟨g,_,rfl⟩ | inside) | ⟨g,_,rfl⟩
  · simp [V19SZKPhaseGates.flip, Command.level]
  · have result := controlled_level_le _ _ _ _ _ inside
    simpa using result
  · simp [V19SZKPhaseGates.flip, Command.level]

end
end OwfCommit.V19SZKPhaseReflection
