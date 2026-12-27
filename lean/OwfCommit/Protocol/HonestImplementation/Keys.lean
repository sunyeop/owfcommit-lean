import OwfCommit.Trees.TreeScheduleParameters

/-! The receiver's two traversal orders each visit every public key exactly once when shape identifiers are distinct. -/
namespace OwfCommit.HonestImplementationKeys

open NativeHonestTree NativeTape.Reader
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

theorem shared (T : TwoPhaseTape) (image : Message → Message) :
    (T.firstTree image).preorderIds = (shapeOf T).ids ∧
    T.secondTree.preorderIds = (shapeOf T).ids := by
  induction T with
  | source => exact ⟨rfl,rfl⟩
  | parent j p q a ch ih =>
    simp only [TwoPhaseTape.firstTree,TwoPhaseTape.secondTree,shapeOf,Tree.join,Job.parent,
      Tree.preorderIds,Shape.ids,fun i => (ih i).1,fun i => (ih i).2]
    exact ⟨trivial,trivial⟩

theorem keys (S : Shape) (no : S.ids.Nodup) :
    ((firstSources S ++ firstParents S).map Prod.fst).Nodup ∧
    ((secondOrder S).map Prod.fst).Nodup := by
  let code := fun _ : Bits 0 => ([] : Message)
  let T := (tree code S).read (fun _ => false)
  have e : shapeOf T = S := tree_shape _ _ _
  have ids : (shapeOf T).ids.Nodup := e.symm ▸ no
  have J := shared T id
  have f : ((T.firstTree id).postorder.map Job.id).Nodup :=
    (T.firstTree id).postorder_perm_ids.symm.nodup (J.1.symm ▸ ids)
  have g : (T.secondTree.postorder.map Job.id).Nodup :=
    T.secondTree.postorder_perm_ids.symm.nodup (J.2.symm ▸ ids)
  have first := ((T.firstTree id).postorder_perm_firstOrder.map Job.id).nodup f
  obtain ⟨A,B⟩ := firstMetadata id T
  have eq (l : List Job) : (publicJobs l).map Prod.fst = l.map Job.id := by
    simp [publicJobs,List.map_map,Function.comp_def]
  rw [← e,← A,← B,← secondMetadata,List.map_append,eq,eq,eq,← List.map_append]
  exact ⟨first,g⟩

end OwfCommit.HonestImplementationKeys
