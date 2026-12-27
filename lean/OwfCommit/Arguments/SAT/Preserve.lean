import OwfCommit.Arguments.SAT.Tour
import OwfCommit.Arguments.SAT.Edge

/-! The order of the satisfying tour is a permutation of all vertex numbers.
Encoding this permutation yields exactly the specified witness word. -/
namespace OwfCommit.Sat
open HamiltonianProtocol
noncomputable section

private theorem encode_list {α : Type} {n : ℕ} (enc : α → Message) (p : Fin n → α) :
    GraphWire.encodeVector enc p = (List.ofFn p).flatMap enc := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [GraphWire.encodeVector, List.ofFn_succ, List.flatMap_cons, ih]
    rfl

/-- At the last position, the closing edge goes back to the first element. -/
private theorem cyclic {α : Type} {R : α → α → Prop} {l : List α} {x : α} {k : ℕ}
    (len : l.length = k+1) (head : l.head? = some x) (walk : (l ++ [x]).IsChain R)
    (i : Fin (k+1)) :
    R (l[i.val]'(by omega)) (l[(i+1).val]'(by rw [len]; exact (i+1).isLt)) := by
  have step := walk.getElem i.val (by simp only [List.length_append,List.length_singleton]; omega)
  rw [List.getElem_append_left (by omega)] at step
  by_cases last : i = Fin.last k
  · subst i
    rw [List.getElem_append_right (by simp [len])] at step
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at head
    simpa only [Fin.val_last,len,Nat.sub_self,List.getElem_cons_zero,
      Fin.last_add_one,Fin.val_zero,Option.some.inj head] using step
  · rw [List.getElem_append_left (by
      have := Fin.lt_last_iff_ne_last.mpr last
      rw [Fin.lt_def,Fin.val_last] at this
      omega)] at step
    simpa only [Fin.val_add_one,ite_eq_right last] using step

variable {v c : ℕ} (F : Formula v c) (s : Assignment v) (h : Satisfies F s)

private def visit (sat : Satisfies F s) : Fin (tour F s).length ≃ Vertex v c :=
  Equiv.ofBijective (tour F s).get
    ⟨List.nodup_iff_injective_get.mp (tour_nodup F s),
      fun z => List.mem_iff_get.mp (mem_tour F s sat z)⟩

include h in
private theorem tour_size : (tour F s).length = lastIndex v c + 1 := by
  simpa only [Fintype.card_fin] using
    Fintype.card_congr ((visit F s h).trans (index v c))

private def order (sat : Satisfies F s) : Relabeling (lastIndex v c + 1) :=
  (finCongr (tour_size F s sat).symm).trans ((visit F s sat).trans (index v c))

private theorem order_list : List.ofFn (order F s h) = (tour F s).map (index v c) := by
  apply List.ext_getElem
  · rw [List.length_ofFn,List.length_map,tour_size F s h]
  · intro i hi hj
    rw [List.getElem_ofFn,List.getElem_map]
    rfl

private theorem encoded : witness F s = DirectedHamiltonian.encodeOrder (order F s h) := by
  rw [DirectedHamiltonian.encodeOrder,encode_list,order_list,List.flatMap_map]
  rfl

include h in
theorem preserve : DirectedHamiltonian.relation (statement F) (witness F s) := by
  rw [statement,encoded F s h,DirectedHamiltonian.relation_encoded]
  intro i
  exact (graph_iff F _ _).mpr
    (cyclic (tour_size F s h) (tour_head F s) (tour_chain F s) i)

end
end OwfCommit.Sat
