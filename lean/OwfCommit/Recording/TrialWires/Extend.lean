import OwfCommit.Recording.TrialWires.Unitary
import OwfCommit.Recording.HeavySources.WorkspaceSender

/-! Canonical dilation commutes with adding an untouched register, even
off the initialized columns. The added register can be an earlier slot. -/
namespace OwfCommit.TrialWireExtend

open ClassicalInteraction Matrix HeavyWorkspaceSender
open InstrumentDilation (coordinate workspace embed blank zeroEmbedding)
open TrialWireUnitary (swap diff start)
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {d w : ℕ} {X : Type} [Fintype X] (L : Layout d w) (J : Instrument X d)

def wide : Layout (d * workspace J) w where
  dim := L.dim * workspace J
  coordinates :=
    { toFun := fun i =>
        let a := finProdFinEquiv.symm i
        let b := L.coordinates a.1
        (finProdFinEquiv (b.1,a.2),b.2)
      invFun := fun i =>
        let a := finProdFinEquiv.symm i.1
        finProdFinEquiv (L.coordinates.symm (a.1,i.2),a.2)
      left_inv := by
        intro i
        obtain ⟨⟨x,r⟩,rfl⟩ := finProdFinEquiv.surjective i
        simp
      right_inv := by
        rintro ⟨i,s⟩
        obtain ⟨⟨x,r⟩,rfl⟩ := finProdFinEquiv.surjective i
        simp }

theorem wide_entry (i : Fin d) (r : Fin (workspace J)) (s : Fin w) :
    (wide L J).coordinates.symm (finProdFinEquiv (i,r),s) =
      finProdFinEquiv (L.coordinates.symm (i,s),r) := by
  change finProdFinEquiv (L.coordinates.symm ((finProdFinEquiv.symm
    (finProdFinEquiv (i,r))).1,s), (finProdFinEquiv.symm (finProdFinEquiv (i,r))).2) = _
  rw [Equiv.symm_apply_apply]

theorem extend_start :
    L.extend (wide L J) (start J) = start (instrument L J) := by
  ext x y : 1
  obtain ⟨⟨x,s⟩,rfl⟩ := (wide L J).coordinates.symm.surjective x
  obtain ⟨⟨i,r⟩,rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨j,t⟩,rfl⟩ := L.coordinates.symm.surjective y
  rw [Layout.extend_entry,wide_entry]
  change (if s = t then zeroEmbedding d (blank J) (finProdFinEquiv (i,r)) j else 0) =
    zeroEmbedding L.dim (blank J) (finProdFinEquiv (L.coordinates.symm (i,s),r))
      (L.coordinates.symm (j,t))
  by_cases eq : s = t <;> simp [zeroEmbedding,eq]

theorem extend_embed :
    L.extend (wide L J) (embed J) = embed (instrument L J) := by
  ext x y : 1
  obtain ⟨⟨x,s⟩,rfl⟩ := (wide L J).coordinates.symm.surjective x
  obtain ⟨⟨i,r⟩,rfl⟩ := (coordinate J).surjective x
  obtain ⟨⟨j,t⟩,rfl⟩ := L.coordinates.symm.surjective y
  rw [Layout.extend_entry,InstrumentDilation.embed_coordinate]
  have addr : (wide L J).coordinates.symm (coordinate J (i,r),s) =
      coordinate (instrument L J) (L.coordinates.symm (i,s),r) :=
    wide_entry L J i (InstrumentDilation.index J r) s
  rw [addr,InstrumentDilation.embed_coordinate]
  cases r with
  | none => simp
  | some r => exact (Layout.extend_entry L L (J.kraus r.1 r.2) i j s t).symm

theorem extend_sub {e : ℕ} (M : Layout e w) (A B : Matrix (Fin e) (Fin d) ℂ) :
    L.extend M (A-B) = L.extend M A - L.extend M B := by
  ext i j : 1
  obtain ⟨⟨a,s⟩,rfl⟩ := M.coordinates.symm.surjective i
  obtain ⟨⟨b,t⟩,rfl⟩ := L.coordinates.symm.surjective j
  by_cases eq : s = t <;> simp [Matrix.sub_apply,Layout.extend_entry,eq]

theorem extend_swap :
    (wide L J).extend (wide L J) (swap J) = swap (instrument L J) := by
  have dd : L.extend (wide L J) (diff J) = diff (instrument L J) := by
    rw [diff,extend_sub,extend_start,extend_embed]
    rfl
  rw [swap,extend_sub,Layout.extend_one,Layout.extend_mul _ L,
    ← Layout.extend_adj,dd]
  rfl

end
end OwfCommit.TrialWireExtend
