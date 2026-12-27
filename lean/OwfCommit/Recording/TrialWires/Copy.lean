import OwfCommit.Recording.TrialWires.Report

/-! Copy addressed bits into a fresh register. Reversing the directions
of the CNOTs in a second layer transfers the bits and clears the source. -/
namespace OwfCommit.TrialWireCopy

open ClassicalInteraction FiniteGateSet TrialSubspace SZKPhaseToggle
open CoherentSimulationPad (zeros)
open TrialWireReport (Code state word short reports)
open scoped Classical

noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {r n q m d w : ℕ}

section

variable (a b : Fin n ↪ Fin r) (sep : ∀ i j, a i ≠ b j)

def one (i : Fin n) : Toggle (Fin r) :=
  ⟨[a i],b i,by simp,by simp [(sep i i).symm]⟩

def layer (is : List (Fin n)) := is.map (one a b sep)

theorem unchanged (is : List (Fin n)) (x : Bits r) (s : Fin r)
    (off : ∀ i, s ≠ b i) : execute (layer a b sep is) x s = x s := by
  induction is generalizing x with
  | nil => rfl
  | cons i is ih =>
    change execute (layer a b sep is) ((one a b sep i).apply x) s = _
    rw [ih]
    exact update_other [a i] (b i) x (off i)

theorem effect (is : List (Fin n)) (h : is.Nodup) (x : Bits r) (i : Fin n) :
    execute (layer a b sep is) x (b i) =
      if i ∈ is then xor (x (b i)) (x (a i)) else x (b i) := by
  induction is generalizing x with
  | nil => rfl
  | cons j is ih =>
    change execute (layer a b sep is) ((one a b sep j).apply x) _ = _
    rw [ih h.of_cons]
    by_cases e : i = j
    · subst j
      rw [ite_eq_right (List.nodup_cons.mp h).1,ite_eq_left List.mem_cons_self]
      simp [one,Toggle.apply]
    · have ne : b i ≠ b j := fun h => e (b.injective h)
      simp [List.mem_cons,e,one,Toggle.apply,update_other _ _ _ ne,update_other _ _ _ (sep i j)]

theorem target (x : Bits r) (i : Fin n) :
    execute (layer a b sep (List.finRange n)) x (b i) = xor (x (b i)) (x (a i)) := by
  simpa using effect a b sep _ (List.nodup_finRange n) x i

end

variable (s : Fin n ↪ Fin q)

def src : Fin n ↪ Fin (q+n) where
  toFun i := Fin.castAdd n (s i)
  inj' := fun _ _ h => s.injective (Fin.ext (congrArg (fun i : Fin (q+n) => i.val) h))

def dst (q n : ℕ) : Fin n ↪ Fin (q+n) where
  toFun := Fin.natAdd q
  inj' := fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

theorem sep (i j : Fin n) : src s i ≠ dst q n j := by
  intro h
  have hi : (s i).val = q + j.val := congrArg Fin.val h
  omega

theorem sep' (i j : Fin n) : dst q n i ≠ src s j := (sep s j i).symm

def copy : Code q n := layer (src s) (dst q n) (sep s) (List.finRange n)
def clear : Code q n := layer (dst q n) (src s) (sep' s) (List.finRange n)

theorem copy_length : (copy s).length = n := by simp [copy,layer]
theorem clear_length : (clear s).length = n := by simp [clear,layer]

theorem split (i : Fin q) (j : Fin n) : Fin.castAdd n i ≠ dst q n j := by
  intro h
  have hi : i.val = q + j.val := congrArg Fin.val h
  omega

theorem copied (x : Bits q) :
    execute (copy s) (Fin.append x (zeros n)) = Fin.append x (x ∘ s) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [copy,unchanged _ _ _ _ _ _ (split j)]
    simp
  · change execute _ _ (dst q n j) = _
    rw [copy,target]
    simp [src,dst,zeros]

theorem cleared (x y : Bits q)
    (eq : ∀ i, y (s i) = false) (off : ∀ i, (∀ j, i ≠ s j) → x i = y i) :
    execute (copy s ++ clear s) (Fin.append x (zeros n)) = Fin.append y (x ∘ s) := by
  rw [execute_append,copied]
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · by_cases mem : j ∈ Set.range s
    · obtain ⟨a,rfl⟩ := mem
      change execute _ _ (src s a) = _
      rw [clear,target]
      simp [src,dst,eq]
    · have h : ∀ a, j ≠ s a := fun a eq => mem ⟨a,eq.symm⟩
      have ne : ∀ a, Fin.castAdd n j ≠ src s a :=
        fun a e => h a (Fin.ext (congrArg (fun i : Fin (q+n) => i.val) e))
      rw [clear,unchanged _ _ _ _ _ _ ne,Fin.append_left,Fin.append_left,off j h]
  · change execute _ _ (dst q n j) = _
    rw [clear,unchanged _ _ _ _ _ _ (sep' s j)]
    simp [dst]

def readRun {Z : Type} (decode : Bits n → Z) (time : n ≤ m) : Run Z (2^q) m 1 :=
  step (word (copy s)) (short _ time ((copy_length s).trans_le time)) decode

theorem read_exact {Z : Type} [Fintype Z] [DecidableEq Z]
    (decode : Bits n → Z) (time : n ≤ m) (e : Fin d ↪ Fin (2^q))
    (read : Fin d → Z) (code : Z ↪ Bits n) (back : ∀ z, decode (code z) = z)
    (values : ∀ i, state (e i) ∘ s = code (read i)) :
    Reads e read (readRun s decode time) := by
  refine read_step (word (copy s)) (short _ time ((copy_length s).trans_le time)) e read
    code decode back (reports (copy s) e e (code ∘ read) ?_)
  intro i
  rw [copied,values]
  rfl

def eraseRun (time : 2*n ≤ m) : Run Unit (2^q) m 1 :=
  step (word (copy s ++ clear s)) (short _ (by omega)
    (by rw [List.length_append,copy_length,clear_length]; omega)) (fun _ => ())

theorem erased (time : 2*n ≤ m) (e : Fin d ↪ Fin (2^q))
    (a : Fin (d*w) ↪ Fin (2^q)) (code : Fin w ↪ Bits n)
    (values : ∀ i j, state (a (finProdFinEquiv (i,j))) ∘ s = code j)
    (blank : ∀ i j, state (e i) (s j) = false)
    (same : ∀ i j r, (∀ l, r ≠ s l) → state (a (finProdFinEquiv (i,j))) r = state (e i) r) :
    Resets e a (eraseRun s time) := by
  refine reset_step (word (copy s ++ clear s)) (short _ (by omega)
    (by rw [List.length_append,copy_length,clear_length]; omega)) e a code
      (reports (copy s ++ clear s) a _ _ ?_)
  intro b
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective b
  rw [Equiv.symm_apply_apply,cleared _ _ (state (e i)) (blank i) (same i j),values]
  rfl

end
end OwfCommit.TrialWireCopy
