import OwfCommit.Model.SenderMachine
import OwfCommit.Binding.Reduction.SenderReflection
import OwfCommit.Extraction.CHV.StartupRouting

/-! A realization of the Boolean Kraus instrument in which the reflected
state stays in the sender's physical word space, even away from the blank
environment. The completion outside that space is never executed. -/
namespace OwfCommit.SenderMemoryDilation

open Matrix ClassicalInteraction RewindCircuit ProverResponseLaw
open InstrumentDilation GateOpening MeasuredGateError
open scoped Classical InnerProductSpace
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option allowUnsafeReducibility true in
attribute [local reducible] InstrumentReflection.gates

open private OwfCommit.InstrumentDilation.inner_column OwfCommit.InstrumentDilation.discard_slice
  from OwfCommit.Quantum.InstrumentDilation
open private OwfCommit.ProverResponseLaw.insert_isometry from OwfCommit.Arguments.Graph.ProverResponseLaw
open private OwfCommit.CHVStartupRouting.adaptive_blank from OwfCommit.Extraction.CHV.StartupRouting
open private OwfCommit.InstrumentReflection.flag OwfCommit.InstrumentReflection.projector
  from OwfCommit.Recording.Estimates.InstrumentReflection

private theorem columns {a b : ℕ} (e : Fin a ↪ Fin b) (J : Rect a b) (hJ : Jᴴ * J = 1) :
    ∃ U : Matrix.unitaryGroup (Fin b) ℂ, U.val * ProverResponseLaw.insert e = J := by
  let s := Set.range e
  let g : Fin b → Fin a → ℂ := fun j i => if e i = j then 1 else 0
  let v : Fin b → OpeningSpace b := fun j =>
    WithLp.toLp 2 (fun k => ∑ i, J k i * g j i)
  have ve (i : Fin a) : v (e i) = WithLp.toLp 2 (fun k => J k i) := by
    simp [v,g,e.injective.eq_iff]
  have ortho : Orthonormal ℂ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨_,i,rfl⟩ ⟨_,j,rfl⟩
    change ⟪v (e i),v (e j)⟫_ℂ = _
    rw [ve,ve,OwfCommit.InstrumentDilation.inner_column,hJ,Matrix.one_apply]
    simp [e.injective.eq_iff]
  obtain ⟨B,hB⟩ := ortho.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let U : Operator b := fun i j => WithLp.ofLp (B j) i
  have iso : Uᴴ * U = 1 := by
    ext i j : 1
    rw [← OwfCommit.InstrumentDilation.inner_column, Matrix.one_apply]
    exact (orthonormal_iff_ite.mp B.orthonormal) i j
  refine ⟨⟨U,Matrix.mem_unitaryGroup_iff'.mpr iso⟩,?_⟩
  ext i j : 1
  change (U * ProverResponseLaw.insert e) i j = _
  have hit : e j ∈ s := ⟨j,rfl⟩
  simp [Matrix.mul_apply,ProverResponseLaw.insert,mul_ite,U,hB _ hit,ve]


section Read
variable {G H : SimulatorCost.GateSet} {d : ℕ} (W : GateOpening.Read G H d)
local notation "I" => W.actual
local notation "w" => W.word.workspace
local notation "ins" => ProverResponseLaw.insert

def label (i : Fin w) : Record I := some ⟨W.flag i,i⟩

private theorem injective : Function.Injective (label W) := by
  intro i j h
  let recover : Record I → Option (Fin w) := fun x => x.map fun s => s.2
  exact Option.some.inj (congrArg recover h)

def incoming (z : Fin w) (i : Fin w) : Record I := if i = z then none else label W i

private theorem incoming_inj (z : Fin w) : Function.Injective (incoming W z) := by
  intro i j h
  by_cases hi : i = z <;> by_cases hj : j = z
  · exact hi.trans hj.symm
  · simp [incoming,hi,hj,label] at h
  · simp [incoming,hi,hj,label] at h
  · exact injective W (by simpa only [incoming,ite_eq_right hi,ite_eq_right hj] using h)

def coord (f : Fin w → Record I) (inj : Function.Injective f) :
    Fin (d*w) ↪ Fin (d*workspace I) where
  toFun j := coordinate I ((finProdFinEquiv.symm j).1,f (finProdFinEquiv.symm j).2)
  inj' _ _ eq := by
    have same := (coordinate I).injective eq
    exact finProdFinEquiv.symm.injective (Prod.ext (Prod.mk.inj same).1
      (inj (Prod.mk.inj same).2))

@[simp] theorem at_coord (f : Fin w → Record I) (inj : Function.Injective f)
    (i : Fin d) (j : Fin w) :
    coord W f inj (finProdFinEquiv (i,j)) = coordinate I (i,f j) := by
  simp only [coord,Function.Embedding.coeFn_mk,Equiv.symm_apply_apply]

def entry (z : Fin w) := coord W (incoming W z) (incoming_inj W z)
def exitCoord := coord W (label W) (injective W)

theorem system_entry (z : Fin w) (j : Fin (d*w)) :
    PhysicalReadout.system (entry W z j) = PhysicalReadout.system j := by
  simp [PhysicalReadout.system,entry,coord,coordinate]

theorem enter (z : Fin w) (zero : ∀ j, W.word.blank j = finProdFinEquiv (j,z)) :
    ins (entry W z) * ins W.word.blank = zeroEmbedding d (blank I) := by
  ext i j : 1
  simp [mul_apply,ProverResponseLaw.insert,mul_ite,zero,entry,incoming,coordinate,blank,zeroEmbedding]

theorem leave : ins (exitCoord W) * W.word.targetColumns = embed I := by
  ext i j : 1
  obtain ⟨⟨k,r⟩,rfl⟩ := (coordinate I).surjective i
  rw [embed_coordinate,Matrix.mul_apply,← finProdFinEquiv.sum_comp]
  simp only [ProverResponseLaw.insert,exitCoord,at_coord,Equiv.apply_eq_iff_eq,Prod.mk.injEq,
    Fintype.sum_prod_type,ite_mul,zero_mul,ite_and]
  rcases r with _ | ⟨b,l⟩
  · simp [label]
  · change Fin w at l
    change _ = (if W.flag l = b then kraus d w W.word.targetColumns l else 0) k j
    have eq (a : Fin w) : (some ⟨b,l⟩ : Record I) = label W a ↔ l = a ∧ W.flag a = b := by
      constructor
      · intro h
        let fst : Record I → Option Bool := fun x => x.map Sigma.fst
        let snd : Record I → Option (Fin w) := fun x => x.map fun y => y.2
        exact ⟨Option.some.inj (congrArg snd h),(Option.some.inj (congrArg fst h)).symm⟩
      · rintro ⟨rfl,rfl⟩
        rfl
    by_cases hl : W.flag l = b <;>
      simp [eq,ite_and,hl,kraus,OwfCommit.InstrumentDilation.discard_slice]

def runWord : Matrix.unitaryGroup (Fin (d*w)) ℂ := wordUnitary W.word.target

private theorem extension (z : Fin w) :
    ∃ U : Matrix.unitaryGroup (Fin (d * workspace I)) ℂ,
      U.val * ins (entry W z) = ins (exitCoord W) * (runWord W).val := by
  apply columns
  rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (ins (exitCoord W))ᴴ,
    OwfCommit.ProverResponseLaw.insert_isometry,Matrix.one_mul]
  exact Unitary.coe_star_mul_self _

def realize (z : Fin w) := (extension W z).choose

theorem initialized (z : Fin w) (zero : ∀ j, W.word.blank j = finProdFinEquiv (j,z)) :
    (realize W z).val * zeroEmbedding d (blank I) = embed I := by
  rw [← enter W z zero,← Matrix.mul_assoc,realize,(extension W z).choose_spec,
    Matrix.mul_assoc]
  exact leave W

def physicalPhase (b : Bool) : Operator (d*w) :=
  1 - (2 : ℂ) • EdgeDephasing.selectionProjector
    (fun j => W.flag (finProdFinEquiv.symm j).2 == b)

theorem report (b : Bool) :
    SenderReflection.recordPhase I b * ins (exitCoord W) =
      ins (exitCoord W) * physicalPhase W b := by
  unfold SenderReflection.recordPhase physicalPhase
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul]
  congr 2
  ext i j : 1
  rw [OwfCommit.InstrumentReflection.projector,EdgeDephasing.selectionProjector,
    EdgeDephasing.selectionProjector,Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases eq : i = exitCoord W j
  · subst i
    simp [OwfCommit.InstrumentReflection.flag,exitCoord,coord,label,ProverResponseLaw.insert]
  · simp [ProverResponseLaw.insert,eq]

theorem reflection (z : Fin w) (b : Bool) :
    PhysicalReadout.reflect (InstrumentReflection.gates I (realize W z) b) *
      ins (entry W z) =
      ins (entry W z) * ((runWord W).valᴴ * physicalPhase W b * (runWord W).val) := by
  have forward : (realize W z).val * ins (entry W z) =
      ins (exitCoord W) * (runWord W).val := (extension W z).choose_spec
  have back : (realize W z).valᴴ * ins (exitCoord W) =
      ins (entry W z) * (runWord W).valᴴ := by
    have a := congrArg (fun K => (realize W z).valᴴ * K * (runWord W).valᴴ) forward
    have l : (realize W z).valᴴ * (realize W z).val = 1 := Unitary.coe_star_mul_self _
    have r : (runWord W).val * (runWord W).valᴴ = 1 := Unitary.coe_mul_star_self _
    rw [← Matrix.mul_assoc,l,Matrix.one_mul,Matrix.mul_assoc (realize W z).valᴴ,
      Matrix.mul_assoc (ins (exitCoord W)),r,Matrix.mul_one] at a
    exact a.symm
  rw [SenderReflection.reflection_eq,Matrix.mul_assoc,forward,Matrix.mul_assoc,
    ← Matrix.mul_assoc (SenderReflection.recordPhase I b),report,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,back]
  simp only [Matrix.mul_assoc]

end Read

open SenderMachine

theorem operation_blank (u : Program) (n : ℕ) (q : Query)
    (j : Fin (memory u n)) : (operation u n q).1.blank j = finProdFinEquiv (j,0) := by
  unfold operation
  split
  · rename_i w h
    exact OwfCommit.CHVStartupRouting.adaptive_blank u n _ _ h j
  · rfl

def implementation (P : BitProtocol) (u : Program) (n : ℕ) :
    InstrumentReflection.Implementation (interpreter.circuit P u n) where
  implement t c := realize ((describe P u n).measuredRead t c)
    (0 : Fin (2^(operation u n (.read n t c)).1.env))
  initialized t c := initialized ((describe P u n).measuredRead t c) _
    (operation_blank u n (.read n t c))

open private OwfCommit.PublicModel.Protocol from OwfCommit.Binding.Reduction.PublicModel

def native {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : PublicHashKey.Index F)
    (f : FunctionFamily d) (u : Program) :
    NativeCHVCompiler.Reflection (I := I) (f := f) interpreter u :=
  implementation (OwfCommit.PublicModel.Protocol I f) u

end
end OwfCommit.SenderMemoryDilation
