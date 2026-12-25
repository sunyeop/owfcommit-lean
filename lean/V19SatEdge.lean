import V19SatNumber
import V19SatMatrix

/-! The encoded graph contains exactly the prescribed directed arcs. -/
namespace OwfCommit.V19Sat

theorem graph_iff {v c : ℕ} (F : Formula v c) (x y : Vertex v c) :
    graph F (index v c x) (index v c y) = true ↔ Arc F x y := by
  classical
  rw [graph,edge,index_val,index_val,decide_eq_true_iff]
  unfold Adj
  constructor
  · rintro ⟨a,b,e,g,h⟩
    obtain rfl := number_injective v c e
    obtain rfl := number_injective v c g
    exact h
  · exact fun h => ⟨_,_,rfl,rfl,h⟩

end OwfCommit.V19Sat
