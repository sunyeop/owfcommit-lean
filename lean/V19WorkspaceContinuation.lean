import V19NativeGuessRepair
import V19RetainedWorkspace

/-! The native continuation acts on the sender's data. Previous trial
slots can be kept as spectators or traced out before the continuation. -/
namespace OwfCommit.V19WorkspaceContinuation

open ClassicalInteraction Matrix NativeSenderOpening
open scoped Classical ComplexOrder Kronecker

noncomputable section

/-- Trace out the old slot while retaining the sender memory and the external reference. -/
def partialTrace {d r w : ℕ} (ρ : JointOperator d (r*w)) : JointOperator d r :=
  ∑ z : Fin w, ρ.submatrix (fun p => (p.1,finProdFinEquiv (p.2,z)))
    (fun p => (p.1,finProdFinEquiv (p.2,z)))

private theorem extend_mul_entry {d r : ℕ} (K : Operator d) (ρ : JointOperator d r)
    (a b : Fin d) (u v : Fin r) :
    (extendReference d r K * ρ) (a,u) (b,v) = ∑ c : Fin d, K a c * ρ (c,u) (b,v) := by
  change ((K ⊗ₖ (1 : Operator r)) * ρ) (a,u) (b,v) = _
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kronecker_apply,Matrix.one_apply,
    mul_ite,mul_one,mul_zero,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

private theorem mul_extend_adjoint_entry {d r : ℕ} (K : Operator d) (ρ : JointOperator d r)
    (a b : Fin d) (u v : Fin r) :
    (ρ * (extendReference d r K)ᴴ) (a,u) (b,v) = ∑ c : Fin d, ρ (a,u) (c,v) * star (K b c) := by
  change (ρ * (K ⊗ₖ (1 : Operator r))ᴴ) (a,u) (b,v) = _
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.conjTranspose_apply,
    Matrix.kronecker_apply,Matrix.one_apply,mul_ite,mul_one,mul_zero,apply_ite star,star_zero,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]

/-- Sending or measuring only the sender memory commutes with discarding a spectator slot. -/
theorem partialTrace_branch {X : Type} [Fintype X] {d r w : ℕ} (I : Instrument X d)
    (x : X) (ρ : JointOperator d (r*w)) :
    partialTrace (I.branch x ρ) = I.branch x (partialTrace ρ) := by
  ext ⟨a,u⟩ ⟨b,v⟩ : 1
  simp only [partialTrace,Instrument.branch,Matrix.sum_apply,Matrix.submatrix_apply,
    mul_extend_adjoint_entry,extend_mul_entry,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem partialTrace_pos {d r w : ℕ} {ρ : JointOperator d (r*w)} (positive : ρ.PosSemidef) :
    (partialTrace ρ).PosSemidef :=
  Matrix.posSemidef_sum _ fun _ _ => positive.submatrix _

theorem partialTrace_trace {d r w : ℕ} (ρ : JointOperator d (r*w)) :
    (partialTrace ρ).trace = ρ.trace := by
  unfold partialTrace
  rw [Matrix.trace_sum]
  simp only [Matrix.trace,Matrix.diag,Matrix.submatrix_apply,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  let entry (p : Fin r × Fin w) : ℂ := ρ (a,finProdFinEquiv p) (a,finProdFinEquiv p)
  change (∑ u : Fin r, ∑ z : Fin w, entry (u,z)) = _
  exact (Fintype.sum_prod_type entry).symm.trans
    (finProdFinEquiv.sum_comp fun y => ρ (a,y) (a,y))

section Packed

variable {m d r w : ℕ} (layout : Fin m ≃ Fin d × Fin (r*w))

/-- Express the packed state in data, retained reference and old-slot coordinates. -/
def toJoint (ρ : Operator m) : JointOperator d (r*w) := ρ.submatrix layout.symm layout.symm

/-- Trace out old trial slots and retain the native data and external reference. -/
def marginal (ρ : Operator m) : JointOperator d r := partialTrace (toJoint layout ρ)

/-- The native Kraus matrix tensored with the identity on spectator coordinates. -/
def packedKraus (K : Operator d) : Operator m :=
  (extendReference d (r*w) K).submatrix layout layout

theorem packedKraus_entry (K : Operator d) (p q : Fin m) :
    packedKraus layout K p q =
      if (layout p).2 = (layout q).2 then K (layout p).1 (layout q).1 else 0 := by
  change (K ⊗ₖ (1 : Operator (r*w))) (layout p) (layout q) = _
  rw [Matrix.kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]

variable {Y : Type} [Fintype Y] (J : Instrument Y d) (y : Y)

/-- Execute a native branch on the packed state while keeping all spectator slots. -/
def packedBranch (ρ : Operator m) : Operator m :=
  (J.branch y (toJoint layout ρ)).submatrix layout layout

theorem packedBranch_kraus (ρ : Operator m) :
    packedBranch layout J y ρ = ∑ j, packedKraus layout (J.kraus y j) * ρ * (packedKraus layout (J.kraus y j))ᴴ := by
  ext p q : 1
  simp only [packedBranch, Instrument.branch, Matrix.sum_apply, Matrix.submatrix_apply]
  apply Finset.sum_congr rfl
  intro j _
  let K := extendReference d (r*w) (J.kraus y j)
  have same : (toJoint layout ρ).submatrix layout layout = ρ := by
    ext a b : 1
    simp [toJoint]
  have h : (K * toJoint layout ρ * Kᴴ).submatrix layout layout =
      packedKraus layout (J.kraus y j) * ρ * (packedKraus layout (J.kraus y j))ᴴ := by
    rw [← Matrix.submatrix_mul_equiv (K * toJoint layout ρ) Kᴴ layout layout layout,
      ← Matrix.submatrix_mul_equiv K (toJoint layout ρ) layout layout layout,
      same, ← Matrix.conjTranspose_submatrix]
    rfl
  exact congrFun (congrFun h p) q

/-- Keeping the old slots in the execution and then discarding them gives
the same unnormalized branch on the data and external reference. -/
theorem marginal_packedBranch (ρ : Operator m) :
    marginal layout (packedBranch layout J y ρ) = J.branch y (marginal layout ρ) := by
  have unpacked : toJoint layout (packedBranch layout J y ρ) = J.branch y (toJoint layout ρ) := by
    ext a b : 1
    simp [toJoint, packedBranch]
  rw [marginal, unpacked, partialTrace_branch]
  rfl

theorem trace_packedBranch (ρ : Operator m) :
    (packedBranch layout J y ρ).trace = (J.branch y (marginal layout ρ)).trace := by
  rw [← marginal_packedBranch layout J y ρ, marginal, partialTrace_trace]
  simp only [toJoint, Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact (layout.symm.sum_comp (fun a => packedBranch layout J y ρ a a)).symm

end Packed

section Retained

private def referenceLayout (S : Type) [Fintype S] (r : ℕ) : S × Fin r ≃ Fin (r * Fintype.card S) :=
  (Equiv.prodComm S (Fin r)).trans
    ((Equiv.prodCongr (Equiv.refl (Fin r)) (Fintype.equivFin S)).trans finProdFinEquiv)

variable {X : Type} [Fintype X] {d : ℕ} (I : Instrument X d) (W r : ℕ)

private abbrev Slots := Fin W → V19RetainedWorkspace.Work I

/-- The native continuation ignores every recorded trial slot. -/
def trialLayout : Fin (V19RetainedWorkspace.dim I W r) ≃ Fin d × Fin (r * Fintype.card (Slots I W)) :=
  (Fintype.equivFin (V19RetainedWorkspace.Register I W r)).symm.trans
    (Equiv.prodCongr (Equiv.refl _) (referenceLayout (Slots I W) r))

variable (i : Fin W)

private abbrev OtherSlots := {j : Fin W // j ≠ i} → V19RetainedWorkspace.Work I

/-- Repair may act jointly on the data and the slot just used. The other
slots and the retained reference lie outside this active subsystem. -/
def currentLayout : Fin (V19RetainedWorkspace.dim I W r) ≃
    Fin (d * InstrumentDilation.workspace I) × Fin (r * Fintype.card (OtherSlots I W i)) :=
  (Fintype.equivFin (V19RetainedWorkspace.Register I W r)).symm.trans
    ((V19RetainedWorkspace.split I W r i).trans
      (Equiv.prodCongr (Equiv.refl _) (referenceLayout (OtherSlots I W i) r)))

/-- The current-slot layout implements the existing on-slot action. -/
theorem currentKraus_eq_onSlot (K : Operator (d * InstrumentDilation.workspace I)) :
    packedKraus (currentLayout I W r i) K = V19RetainedWorkspace.onSlot I W r i K := by
  let e := Fintype.equivFin (V19RetainedWorkspace.Register I W r)
  have h (p q : V19RetainedWorkspace.Register I W r) :
      packedKraus (currentLayout I W r i) K (e p) (e q) =
        V19RetainedWorkspace.onSlot I W r i K (e p) (e q) := by
    rw [packedKraus_entry, V19RetainedWorkspace.onSlot_entry]
    simp [currentLayout, e, Prod.map]
  ext p q : 1
  simpa only [e.apply_symm_apply] using h (e.symm p) (e.symm q)

/-- A repair with Kraus maps on data and the current slot commutes with
discarding only the other slots. Its active slot is kept in the marginal. -/
theorem repair_marginal {Y : Type} [Fintype Y]
    (repair : Instrument Y (d * InstrumentDilation.workspace I)) (y : Y)
    (ρ : Operator (V19RetainedWorkspace.dim I W r)) :
    marginal (currentLayout I W r i)
        (∑ j, V19RetainedWorkspace.onSlot I W r i (repair.kraus y j) * ρ *
          (V19RetainedWorkspace.onSlot I W r i (repair.kraus y j))ᴴ) =
      repair.branch y (marginal (currentLayout I W r i) ρ) := by
  simp_rw [← currentKraus_eq_onSlot I W r i, ← packedBranch_kraus, marginal_packedBranch]

end Retained

section Native

open V19PublicKey

variable {F : NativeTargetHash.Family} {len : ℕ → ℕ} (K : Index F) (f : FunctionFamily len)
  {C : Circuit} (n : ℕ) (R : PublicStop.Rule) (negate : Bool)
private abbrev A := V19Grid.schedule K.wire f
variable (normal : (A K f).normal n = true) (component : Fin ((A K f).componentsPred n+1))
  (i : Fin ((A K f).copies.count n)) (t : Transcript) (mask : Message) (c : C.Control)
  {X : Type} [Fintype X] (trial : Instrument X C.memory) (W r : ℕ)

/-- The native fair guessing score on a full retained recorder state is
the native Boolean effect on the data/reference marginal. -/
theorem native_score (ρ : Operator (V19RetainedWorkspace.dim trial W r)) :
    ((packedBranch (trialLayout trial W r)
      (V19GuessEffect.guessingInstrument K f n R negate normal component i t mask c) true ρ).trace).re =
      ((extendReference C.memory r (V19GuessEffect.binaryEffect K f n R negate normal component i t mask c)) *
        marginal (trialLayout trial W r) ρ).trace.re := by
  rw [trace_packedBranch]
  exact V19NativeGuessRepair.native_score K f n R negate normal component i t mask c _

end Native
end
end OwfCommit.V19WorkspaceContinuation

