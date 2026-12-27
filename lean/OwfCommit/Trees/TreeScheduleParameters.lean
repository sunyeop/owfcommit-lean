import OwfCommit.Trees.NativeTreeProtocol
import OwfCommit.Trees.NativeTreeSchedule

/-!
# The public schedule for the two-phase tree

Relate the two processing orders to the node identifiers. The resulting width and
well-formedness laws justify the public schedule at every depth.
-/

namespace OwfCommit.NativeHonestTree

private theorem flatten_perm_ofFn {A : Type} {n : ℕ} (l r : Fin n → List A)
    (p : ∀ i, (l i).Perm (r i)) : (List.ofFn l).flatten.Perm (List.ofFn r).flatten := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    simp only [List.ofFn_succ, List.flatten_cons]
    exact (p 0).append (ih (fun i => l i.succ) (fun i => r i.succ) (fun i => p i.succ))

private theorem flatten_append_perm {A : Type} {n : ℕ} (l r : Fin n → List A) :
    (List.ofFn fun i => l i ++ r i).flatten.Perm ((List.ofFn l).flatten ++ (List.ofFn r).flatten) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    let ls := (List.ofFn fun i : Fin n => l i.succ).flatten
    let rs := (List.ofFn fun i : Fin n => r i.succ).flatten
    simp only [List.ofFn_succ, List.flatten_cons]
    apply ((ih (fun i => l i.succ) (fun i => r i.succ)).append_left (l 0 ++ r 0)).trans
    have swap : (r 0 ++ ls).Perm (ls ++ r 0) := List.perm_append_comm
    simpa only [List.append_assoc, ls, rs] using (swap.append_right rs).append_left (l 0)

private theorem flatten_map_ofFn {A B : Type} {n : ℕ} (f : A → B) (l : Fin n → List A) :
    (List.ofFn l).flatten.map f = (List.ofFn fun i => (l i).map f).flatten := by
  simp [List.map_flatten, List.map_ofFn, Function.comp_def]

/-- The sources-first and pure postorder traversals visit the same job
slots. This permutation changes only their public order. -/
theorem Tree.postorder_perm_firstOrder (T : Tree) : T.postorder.Perm T.firstOrder := by
  induction T with
  | leaf => exact .refl _
  | parent j ar ch ih =>
    let src := fun i : Fin ar => (ch i).sources
    let ps := fun i : Fin ar => (ch i).parents
    have first : (List.ofFn fun i : Fin ar => (ch i).postorder).flatten.Perm
        (List.ofFn fun i : Fin ar => src i ++ ps i).flatten :=
      flatten_perm_ofFn _ _ ih
    have second := flatten_append_perm src ps
    simpa [Tree.firstOrder, Tree.postorder, Tree.sources, Tree.parents, List.append_assoc, src, ps] using
      (first.trans second).append_right [j]

def Tree.preorderIds : Tree → List ℕ
  | .leaf j => [j.id]
  | .parent j ar ds => j.id :: (List.ofFn fun i : Fin ar => (ds i).preorderIds).flatten

theorem Tree.postorder_perm_ids (T : Tree) : (T.postorder.map Job.id).Perm T.preorderIds := by
  induction T with
  | leaf => exact .refl _
  | parent j ar ds ih =>
    simp only [Tree.preorderIds, Tree.postorder, List.map_append, List.map_singleton, flatten_map_ofFn]
    exact ((flatten_perm_ofFn _ _ ih).append_right [j.id]).trans List.perm_append_comm

end OwfCommit.NativeHonestTree

namespace OwfCommit.NativeTreeProtocol

open NativeHonestTree

def phaseNode (phase : Bool) (pair : NodeSpec × NodeSpec) : NodeSpec := if phase then pair.2 else pair.1

theorem shapeTree_root (phase : Bool) (width : ℕ) (F : Shape) :
    (shapeTree phase width F).rootJob.spec = phaseNode phase (rootSpec F) := by
  cases F <;> rfl

/-- Public numerical checks at a supplied phase's source and parent grids. -/
def Shape.widthLaw (phase : Bool) (width : ℕ) : Shape → Prop
  | .source _ p q => (phaseNode phase (p,q)).inputWidth = width
  | .parent _ p q arity children =>
    (List.ofFn fun i : Fin arity => (phaseNode phase (rootSpec (children i))).outputWidth).sum =
      (phaseNode phase (p,q)).inputWidth ∧ ∀ i, widthLaw phase width (children i)

theorem shapeTree_localWidths (phase : Bool) (width : ℕ) (F : Shape)
    (h : Shape.widthLaw phase width F) : (shapeTree phase width F).localWidths := by
  induction F with
  | source id p q =>
    refine ⟨List.replicate width false,rfl,?_⟩
    simpa only [List.length_replicate, phaseNode] using h.symm
  | parent id p q arity children ih =>
    refine ⟨rfl,?_,fun i => ih i (h.2 i)⟩
    simpa only [shapeTree_root, phaseNode, Job.parent] using h.1

theorem shapeTree_ids (phase : Bool) (width : ℕ) (F : Shape) : (shapeTree phase width F).preorderIds = F.ids := by
  induction F with
  | source => rfl
  | parent id p q arity children ih =>
    simp only [shapeTree, Tree.join, Job.parent, NativeHonestTree.Tree.preorderIds, Shape.ids, ih]

theorem shapeTree_first_wellFormed (width : ℕ) (F : Shape) (h : Shape.widthLaw false width F) (keys : F.ids.Nodup) :
    wellFormed [] (shapeTree false width F).firstOrder := by
  let T := shapeTree false width F
  have np : (T.postorder.map Job.id).Nodup := T.postorder_perm_ids.symm.nodup (by rw [shapeTree_ids]; exact keys)
  apply T.firstOrder_wellFormed (shapeTree_localWidths false width F h) []
  have nf : (T.firstOrder.map Job.id).Nodup := (T.postorder_perm_firstOrder.map Job.id).nodup np
  simpa [WidthLog.extend, WidthLog.ids, List.map_map, Function.comp_def, Job.publicWidth] using nf

theorem shapeTree_second_wellFormed (width : ℕ) (F : Shape) (h : Shape.widthLaw true width F) (keys : F.ids.Nodup) :
    wellFormed [] (shapeTree true width F).postorder := by
  let T := shapeTree true width F
  have np : (T.postorder.map Job.id).Nodup := T.postorder_perm_ids.symm.nodup (by rw [shapeTree_ids]; exact keys)
  apply T.postorder_wellFormed (shapeTree_localWidths true width F h) []
  simpa [WidthLog.extend, WidthLog.ids, List.map_map, Function.comp_def, Job.publicWidth] using np

private theorem rootSpec_regular (widths : ℕ → NodeSpec × NodeSpec) (depth start : ℕ) :
    rootSpec (Shape.regular widths depth start) = widths depth := by cases depth <;> rfl

theorem regular_widthLaw (phase : Bool) (u : ℕ) (widths : ℕ → NodeSpec × NodeSpec) (depth start : ℕ)
    (source : (phaseNode phase (widths 0)).inputWidth = u)
    (parent : ∀ j < depth,
      (phaseNode phase (widths (j+1))).inputWidth = 7*(phaseNode phase (widths j)).outputWidth) :
    Shape.widthLaw phase u (Shape.regular widths depth start) := by
  induction depth generalizing start with
  | zero => exact source
  | succ j ih =>
    refine ⟨?_,fun i => ih _ (fun z hz => parent z (Nat.lt_succ_of_lt hz))⟩
    simp only [rootSpec_regular, parent j (Nat.lt_succ_self j), List.ofFn_const, List.sum_replicate]
    rfl

/-- Source, internal-node and root input widths determine the sizes of all words in the
schedule. The tree layout gives distinct node identifiers. -/
theorem thresholdTree_widthLaw (phase : Bool) (u rootChildren depth : ℕ) (root : NodeSpec × NodeSpec)
    (widths : ℕ → NodeSpec × NodeSpec)
    (source : (phaseNode phase (widths 0)).inputWidth = u)
    (parent : ∀ j < depth,
      (phaseNode phase (widths (j+1))).inputWidth = 7*(phaseNode phase (widths j)).outputWidth)
    (rootWidth : (phaseNode phase root).inputWidth = rootChildren*(phaseNode phase (widths depth)).outputWidth) :
    Shape.widthLaw phase u (Shape.thresholdTree rootChildren depth root widths) := by
  refine ⟨?_,fun i => regular_widthLaw phase u widths depth _ source parent⟩
  simp [rootSpec_regular, List.ofFn_const, List.sum_replicate, rootWidth]

/-- Derive the schedule required by `checkedCode` from the arithmetic of the leaf,
internal-node and root widths in each phase. -/
theorem thresholdTree_wellFormed (u v rootChildren depth : ℕ) (root : NodeSpec × NodeSpec)
    (widths : ℕ → NodeSpec × NodeSpec)
    (s₁ : (widths 0).1.inputWidth = u) (s₂ : (widths 0).2.inputWidth = v)
    (p₁ : ∀ j < depth, (widths (j+1)).1.inputWidth = 7*(widths j).1.outputWidth)
    (p₂ : ∀ j < depth, (widths (j+1)).2.inputWidth = 7*(widths j).2.outputWidth)
    (r₁ : root.1.inputWidth = rootChildren*(widths depth).1.outputWidth)
    (r₂ : root.2.inputWidth = rootChildren*(widths depth).2.outputWidth) :
    let F := Shape.thresholdTree rootChildren depth root widths
    wellFormed [] (shapeTree false u F).firstOrder ∧ wellFormed [] (shapeTree true v F).postorder := by
  let F := Shape.thresholdTree rootChildren depth root widths
  have keys : F.ids.Nodup := Shape.thresholdTree_ids_nodup _ _ _ _
  exact ⟨shapeTree_first_wellFormed u F (thresholdTree_widthLaw false u _ _ _ _ s₁ p₁ r₁) keys,
    shapeTree_second_wellFormed v F (thresholdTree_widthLaw true v _ _ _ _ s₂ p₂ r₂) keys⟩

end OwfCommit.NativeTreeProtocol
