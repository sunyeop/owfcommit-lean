import OwfCommit.Recording.HeavySources.WorkspaceSender
import OwfCommit.Recording.Estimates.InstrumentReflection

/-! The native distinguisher acts on the opening data while the recorder
retains its history. Lift its actual reversible implementation, including
its behavior off the initialized subspace, through the output layout. -/
namespace OwfCommit.HeavyWorkspaceReflection

open ClassicalInteraction Matrix NativeSenderOpening ProverInstruments HeavyWorkspaceSender
open InstrumentDilation
open scoped Classical Kronecker
noncomputable section

variable {d w : ℕ} (A : Layout d w)

def expanded (u : ℕ) : Layout (d*u) w where
  dim := A.dim*u
  coordinates :=
    { toFun := fun z =>
        let p := (finProdFinEquiv : Fin A.dim × Fin u ≃ _).symm z
        (finProdFinEquiv ((A.coordinates p.1).1,p.2), (A.coordinates p.1).2)
      invFun := fun z =>
        let p := (finProdFinEquiv : Fin d × Fin u ≃ _).symm z.1
        finProdFinEquiv (A.coordinates.symm (p.1,z.2),p.2)
      left_inv := by intro z; simp; exact finProdFinEquiv.apply_symm_apply z
      right_inv := by rintro ⟨z,s⟩; simp; exact finProdFinEquiv.apply_symm_apply z }

private theorem position {u : ℕ} (a : Fin d) (s : Fin w) (k : Fin u) :
    (expanded A u).coordinates.symm (finProdFinEquiv (a,k),s) = finProdFinEquiv (A.coordinates.symm (a,s),k) := by
  change finProdFinEquiv (A.coordinates.symm ((finProdFinEquiv.symm (finProdFinEquiv (a,k))).1,s),
    (finProdFinEquiv.symm (finProdFinEquiv (a,k))).2) = _
  rw [Equiv.symm_apply_apply]

def unitary (U : Matrix.unitaryGroup (Fin d) ℂ) : Matrix.unitaryGroup (Fin A.dim) ℂ :=
  ⟨A.extend A (U : Operator d), Matrix.mem_unitaryGroup_iff'.mpr (by
    change (A.extend A (U : Operator d))ᴴ * A.extend A (U : Operator d) = 1
    have inverse : (U : Operator d)ᴴ * (U : Operator d) = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
    rw [Layout.extend_adj,← Layout.extend_mul,inverse,Layout.extend_one])⟩

private theorem coord_cases (u : ℕ) (x : Fin (A.dim*u)) :
    ∃ (a : Fin d) (k : Fin u) (s : Fin w), x = (expanded A u).coordinates.symm (finProdFinEquiv (a,k),s) := by
  obtain ⟨⟨p,k⟩,rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨a,s⟩,rfl⟩ := A.coordinates.symm.surjective p
  exact ⟨a,k,s,(position A a s k).symm⟩

theorem initialized_layout {u : ℕ} (z : Fin u) :
    A.extend (expanded A u) (zeroEmbedding d z) = zeroEmbedding A.dim z := by
  ext x j : 1
  obtain ⟨a,k,s,rfl⟩ := coord_cases A u x
  obtain ⟨⟨b,t⟩,rfl⟩ := A.coordinates.symm.surjective j
  rw [Layout.extend_entry,position]
  by_cases h : s=t <;> simp [zeroEmbedding,h]

variable {X : Type} [Fintype X] (J : Instrument X d)

theorem kraus_layout :
    A.extend (expanded A (workspace J)) (embed J) = embed (instrument A J) := by
  ext x j : 1
  obtain ⟨a,k,s,rfl⟩ := coord_cases A (workspace J) x
  obtain ⟨label,rfl⟩ := (index J).surjective k
  obtain ⟨⟨b,t⟩,rfl⟩ := A.coordinates.symm.surjective j
  rw [Layout.extend_entry,position]
  change (if s=t then embed J (coordinate J (a,label)) b else 0) =
    embed (instrument A J) (coordinate (instrument A J) (A.coordinates.symm (a,s),label)) (A.coordinates.symm (b,t))
  rw [embed_coordinate,embed_coordinate (instrument A J) (A.coordinates.symm (a,s)) (A.coordinates.symm (b,t)) label]
  cases label with
  | none => simp
  | some p => exact (Layout.extend_entry A A (J.kraus p.1 p.2) a b s t).symm

theorem selection_layout (p : Fin d → Bool) :
    A.extend A (EdgeDephasing.selectionProjector p) =
      EdgeDephasing.selectionProjector (fun x => p (A.coordinates x).1) := by
  ext x y : 1
  obtain ⟨⟨a,s⟩,rfl⟩ := A.coordinates.symm.surjective x
  obtain ⟨⟨b,t⟩,rfl⟩ := A.coordinates.symm.surjective y
  rw [Layout.extend_entry]
  by_cases hab : a = b <;> by_cases hst : s = t <;>
    simp [EdgeDephasing.selectionProjector,hab,hst]

private theorem extend_reflect (P : Operator d) :
    A.extend A (1 - (2 : ℂ) • P) = 1 - (2 : ℂ) • A.extend A P := by
  ext x y : 1
  obtain ⟨⟨a,s⟩,rfl⟩ := A.coordinates.symm.surjective x
  obtain ⟨⟨b,t⟩,rfl⟩ := A.coordinates.symm.surjective y
  simp only [Layout.extend_entry,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply]
  by_cases hab : a = b <;> by_cases hst : s = t <;> simp [hab,hst]

open private OwfCommit.InstrumentReflection.flag OwfCommit.InstrumentReflection.projector
  OwfCommit.InstrumentReflection.flag_record from OwfCommit.Recording.Estimates.InstrumentReflection

variable (D : Instrument Bool d)
local notation "wide₀" => expanded A (workspace D)

private theorem lifted_flag (b : Bool) (x : Fin (A.dim*workspace D)) :
    OwfCommit.InstrumentReflection.flag (instrument A D) b x =
      OwfCommit.InstrumentReflection.flag D b ((wide₀).coordinates x).1 := by
  obtain ⟨a,k,s,rfl⟩ := coord_cases A (workspace D) x
  obtain ⟨label,rfl⟩ := (index D).surjective k
  rw [Equiv.apply_symm_apply,position]
  change OwfCommit.InstrumentReflection.flag (instrument A D) b
    (coordinate (instrument A D) (A.coordinates.symm (a,s),label)) =
      OwfCommit.InstrumentReflection.flag D b (coordinate D (a,label))
  exact (OwfCommit.InstrumentReflection.flag_record (instrument A D) b (A.coordinates.symm (a,s)) label).trans
    (OwfCommit.InstrumentReflection.flag_record D b a label).symm

private theorem projector_layout (b : Bool) :
    (wide₀).extend wide₀ (OwfCommit.InstrumentReflection.projector D b) =
      OwfCommit.InstrumentReflection.projector (instrument A D) b := by
  rw [OwfCommit.InstrumentReflection.projector,selection_layout]
  exact congrArg EdgeDephasing.selectionProjector (funext (fun x => (lifted_flag A D b x).symm))

variable (U : Matrix.unitaryGroup (Fin (d*workspace D)) ℂ)
local notation "G" => InstrumentReflection.gates D U
local notation "H" => InstrumentReflection.gates (instrument A D) (unitary wide₀ U)

set_option maxHeartbeats 1300000 in
theorem accept_layout (b : Bool) : (wide₀).extend wide₀ (G b).accept = (H b).accept := by
  change (wide₀).extend wide₀ ((U : Operator _)ᴴ * OwfCommit.InstrumentReflection.projector D b * (U : Operator (d*workspace D))) = _
  rw [Layout.extend_mul wide₀ wide₀ wide₀,Layout.extend_mul wide₀ wide₀ wide₀,← Layout.extend_adj,projector_layout]
  rfl

theorem reflect_layout (b : Bool) :
    (wide₀).extend wide₀ (PhysicalReadout.reflect (G b)) = PhysicalReadout.reflect (H b) := by
  let small : Operator (d*workspace D) := (G b).accept
  let large : Operator (wide₀).dim := (H b).accept
  change (wide₀).extend wide₀ ((1 : Operator (d*workspace D)) - (2 : ℂ) • small) =
    (1 : Operator (wide₀).dim) - (2 : ℂ) • large
  have same : (wide₀).extend wide₀ small = large := accept_layout A D U b
  rw [← same]
  exact extend_reflect _ _

variable (C : Circuit) (mem : Layout C.memory w) (opening : Layout C.output w) (z : Fin w)
  (L : InstrumentReflection.Implementation C)

/-- The lifted circuit reuses the supplied physical distinguisher and
preserves the full history register under its forward and inverse gates. -/
def implementation : InstrumentReflection.Implementation (circuit C mem opening z) where
  implement t c := unitary (expanded opening (workspace (C.distinguish t c))) (L.implement t c)
  initialized t c := by
    let J := C.distinguish t c
    let big := expanded opening (workspace J)
    have s := congrArg (opening.extend big) (L.initialized t c)
    rw [Layout.extend_mul opening big big] at s
    change big.extend big (L.implement t c : Operator _) * opening.extend big (zeroEmbedding C.output (blank J)) =
      opening.extend big (embed J) at s
    rw [initialized_layout,kraus_layout] at s
    exact s

end
end OwfCommit.HeavyWorkspaceReflection
