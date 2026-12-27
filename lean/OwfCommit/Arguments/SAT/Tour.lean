import OwfCommit.Arguments.SAT.Base

/-! A satisfying assignment gives a directed Hamiltonian tour.
Every row traverses its clause blocks in a fixed direction. Only the
first satisfying row visits the shared vertex of a clause. -/
namespace OwfCommit.Sat
noncomputable section
open scoped Classical

variable {v c : ℕ} (F : Formula v c) (s : Assignment v)

private theorem pick_exists (h : Satisfies F s) (j : Fin c) :
    ∃ i, Pick F s i j := by
  let good := Finset.univ.filter (fun i => F i j (s i) = true)
  obtain ⟨k,hk⟩ := h j
  have ne : good.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩
  refine ⟨good.min' ne, (Finset.mem_filter.mp (good.min'_mem ne)).2, ?_⟩
  intro t ht
  by_contra! ht'
  have ht'' : t ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using ht'⟩
  exact (not_le_of_gt ht) (good.min'_le t ht'')

private theorem pick_unique {i k : Fin (v+1)} {j : Fin c}
    (hi : Pick F s i j) (hk : Pick F s k j) : i = k := by
  rcases lt_trichotomy i k with lt | eq | gt
  · exact absurd (hi.1.symm.trans (hk.2 i lt)) (by decide)
  · exact eq
  · exact absurd (hk.1.symm.trans (hi.2 k gt)) (by decide)

private theorem mem_block (i : Fin (v+1)) (j : Fin c) (z : Vertex v c) :
    z ∈ block F s i j ↔
      z = .a i j ∨ z = .b i j ∨ z = .buf i j.succ ∨ (z = .check j ∧ Pick F s i j) := by
  by_cases h : Pick F s i j <;> simp [block,h]
  tauto

private def owns (i : Fin (v+1)) : Vertex v c → Prop
  | .entry k | .left k | .right k | .buf k _ | .a k _ | .b k _ => k = i
  | .check j => Pick F s i j

private theorem mem_row (i : Fin (v+1)) (z : Vertex v c) :
    z ∈ row F s i ↔ owns F s i z := by
  have mem : z ∈ row F s i ↔ z = .entry i ∨ z ∈ chain F s i := by
    cases h : s i <;> simp [row,h]
  rw [mem]
  cases z with
  | buf k j =>
    cases j using Fin.cases <;> simp [owns,chain,List.mem_flatMap,mem_block,
      show ∀ x : Fin c, (0 : Fin (c+1)) ≠ x.succ from fun x => (Fin.succ_ne_zero x).symm]
  | _ => simp [owns,chain,List.mem_flatMap,mem_block]

theorem mem_tour (h : Satisfies F s) (z : Vertex v c) : z ∈ tour F s := by
  simp only [tour,List.mem_flatMap,List.mem_finRange,true_and,mem_row]
  cases z with
  | check j => exact pick_exists F s h j
  | _ => simp [owns]

private theorem block_nodup (i : Fin (v+1)) (j : Fin c) : (block F s i j).Nodup := by
  by_cases h : Pick F s i j <;> simp [block,h]

private theorem chain_nodup (i : Fin (v+1)) : (chain F s i).Nodup := by
  have core : ((List.finRange c).flatMap (block F s i)).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun j _ => block_nodup F s i j,
      (List.nodup_finRange c).imp ?_⟩
    intro j k ne
    apply List.disjoint_left.mpr
    intro z hz gz
    cases z <;> simp [mem_block] at hz gz <;> grind
  rw [chain,List.nodup_append,List.nodup_append]
  refine ⟨⟨by simp,core,?_⟩,by simp,?_⟩
  · intro x hx y hy eq
    subst y
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl <;> simp [List.mem_flatMap,mem_block] at hy
    obtain ⟨a,ha⟩ := hy
    exact Fin.succ_ne_zero a ha.symm
  · intro x hx y hy eq
    simp only [List.mem_singleton] at hy
    subst y x
    simp [List.mem_flatMap,mem_block] at hx

private theorem row_nodup (i : Fin (v+1)) : (row F s i).Nodup := by
  have absent : Vertex.entry i ∉ chain F s i := by simp [chain,List.mem_flatMap,mem_block]
  cases h : s i <;> simp [row,h,absent,chain_nodup]

theorem tour_nodup : (tour F s).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun i _ => row_nodup F s i,
    (List.nodup_finRange (v+1)).imp ?_⟩
  intro i k ne
  apply List.disjoint_left.mpr
  intro z hz gz
  apply ne
  rw [mem_row] at hz gz
  cases z with
  | check j => exact pick_unique F s hz gz
  | _ => exact Eq.trans (Eq.symm hz) gz

theorem tour_head : (tour F s).head? = some (.entry 0) := by
  rw [tour,List.finRange_succ,List.flatMap_cons,row]
  rfl

section Segments

variable {α : Type} {R : α → α → Prop}

/-- Each segment excludes its initial vertex and includes its final vertex. -/
private theorem path_from {n : ℕ} (p : Fin (n+1) → α) (seg : Fin n → List α)
    (each : ∀ j, (p j.castSucc :: seg j).IsChain R ∧ (seg j).getLast? = some (p j.succ)) :
    (p 0 :: (List.finRange n).flatMap seg).IsChain R ∧
    (p 0 :: (List.finRange n).flatMap seg).getLast? = some (p (Fin.last n)) := by
  induction n with
  | zero => exact ⟨List.isChain_singleton _,rfl⟩
  | succ n ih =>
    obtain ⟨first,last⟩ := ih (fun i => p i.castSucc) (fun i => seg i.castSucc)
      (fun i => by simpa only [Fin.castSucc_succ] using each i.castSucc)
    obtain ⟨ends,atEnd⟩ := each (Fin.last n)
    rw [List.finRange_succ_last,List.flatMap_append,List.flatMap_map,List.flatMap_singleton,
      ← List.cons_append]
    refine ⟨first.append (List.isChain_cons.mp ends).2 ?_, ?_⟩
    · rw [last]
      intro x hx
      cases Option.some.inj hx
      exact (List.isChain_cons.mp ends).1
    · rw [List.getLast?_append,atEnd,Fin.succ_last]
      rfl

/-- Each segment includes its initial vertex and excludes its final vertex. -/
private theorem path_to {n : ℕ} (p : Fin (n+1) → α) (seg : Fin n → List α)
    (each : ∀ j, (seg j).head? = some (p j.castSucc) ∧ (seg j ++ [p j.succ]).IsChain R) :
    ((List.finRange n).flatMap seg ++ [p (Fin.last n)]).IsChain R ∧
    ((List.finRange n).flatMap seg ++ [p (Fin.last n)]).head? = some (p 0) := by
  induction n with
  | zero => exact ⟨List.isChain_singleton _,rfl⟩
  | succ n ih =>
    obtain ⟨rest,start⟩ := ih (fun i => p i.succ) (fun i => seg i.succ)
      (fun i => by simpa only [Fin.castSucc_succ] using each i.succ)
    obtain ⟨atStart,ends⟩ := each 0
    rw [List.finRange_succ,List.flatMap_cons,List.flatMap_map,List.append_assoc,
      ← Fin.succ_last]
    refine ⟨ends.left_of_append.append rest ?_, ?_⟩
    · rw [start]
      exact (List.isChain_append.mp ends).2.2
    · rw [List.head?_append,atStart,Fin.castSucc_zero]
      rfl

end Segments

private def direction (b : Bool) (x y : Vertex v c) : Prop :=
  if b then Arc F x y else Arc F y x

private theorem block_chain (i : Fin (v+1)) (j : Fin c) :
    (Vertex.buf i j.castSucc :: block F s i j).IsChain (direction F (s i)) ∧
    (block F s i j).getLast? = some (.buf i j.succ) := by
  constructor
  · by_cases pick : Pick F s i j
    · have ok := pick.1
      cases val : s i <;> rw [val] at ok <;>
        simp only [block,ite_eq_left pick,List.cons_append,List.nil_append,List.isChain_cons_cons,
          List.isChain_singleton,and_true,direction,Bool.false_eq_true,ite_false,ite_true]
      · exact ⟨.afterA i j,.leaveF i j ok,.enterF i j ok,.beforeB i j⟩
      · exact ⟨.beforeA i j,.enterT i j ok,.leaveT i j ok,.afterB i j⟩
    · cases s i <;>
        simp only [block,ite_eq_right pick,List.cons_append,List.nil_append,List.isChain_cons_cons,
          List.isChain_singleton,and_true,direction,Bool.false_eq_true,ite_false,ite_true]
      · exact ⟨.afterA i j,.back i j,.beforeB i j⟩
      · exact ⟨.beforeA i j,.direct i j,.afterB i j⟩
  · rw [block,List.getLast?_append]
    rfl

private theorem chain_path (i : Fin (v+1)) :
    (chain F s i).IsChain (direction F (s i)) := by
  obtain ⟨walk,last⟩ := path_from (Vertex.buf i) (block F s i) (block_chain F s i)
  have left : direction F (s i) (.left i) (.buf i 0) := by
    cases s i
    · exact Arc.leftOut i
    · exact Arc.leftIn i
  have right : direction F (s i) (.buf i (Fin.last c)) (.right i) := by
    cases s i
    · exact Arc.rightIn i
    · exact Arc.rightOut i
  change (Vertex.left i :: ((Vertex.buf i 0 :: (List.finRange c).flatMap
    (block F s i)) ++ [Vertex.right i])).IsChain (direction F (s i))
  refine (walk.append (List.isChain_singleton _) ?_).cons ?_
  · rw [last]
    simpa using right
  · simp only [List.head?_append,List.head?_cons,Option.or_some,Option.mem_def,Option.some.injEq]
    rintro _ rfl
    exact left

private theorem row_path (i : Fin (v+1)) :
    (row F s i ++ [Vertex.entry (i+1)]).IsChain (Arc F) := by
  have walk := chain_path F s i
  have first : (chain F s i).head? = some (.left i) := rfl
  have last : (chain F s i).getLast? = some (.right i) := by
    rw [chain,List.getLast?_append]
    rfl
  rw [row]
  cases val : s i <;> rw [val] at walk
  · simp only [Bool.false_eq_true,ite_false,List.cons_append]
    have back : (chain F s i).reverse.IsChain (Arc F) := List.isChain_reverse.mpr walk
    refine (back.append (List.isChain_singleton _) ?_).cons ?_
    · simp [first,Arc.exitL]
    · simp [List.head?_append,last,Arc.startR]
  · simp only [ite_true,List.cons_append]
    have forward : (chain F s i).IsChain (Arc F) := walk
    refine (forward.append (List.isChain_singleton _) ?_).cons ?_
    · simp [last,Arc.exitR]
    · simp [List.head?_append,first,Arc.startL]

theorem tour_chain : (tour F s ++ [Vertex.entry 0]).IsChain (Arc F) := by
  let p (i : Fin (v+1+1)) : Vertex v c := .entry (Fin.ofNat (v+1) i.val)
  have part : ∀ i : Fin (v+1), (row F s i).head? = some (p i.castSucc) ∧
      (row F s i ++ [p i.succ]).IsChain (Arc F) := by
    intro i
    have right : p i.succ = .entry (i+1) := by
      apply congrArg Vertex.entry
      apply Fin.ext
      simp only [Fin.val_ofNat,Fin.val_succ,Fin.val_add,Fin.val_one',Nat.add_mod_mod]
    rw [right]
    exact ⟨by simp [p,row],row_path F s i⟩
  have h := (path_to p (row F s) part).1
  simpa only [tour,p,Fin.val_last,Fin.ofNat_self] using h

end
end OwfCommit.Sat
