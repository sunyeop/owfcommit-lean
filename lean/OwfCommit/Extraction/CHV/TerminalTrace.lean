import OwfCommit.Extraction.CHV.Blockwise
import OwfCommit.Extraction.CHV.ScheduleComparison
import OwfCommit.Binding.CompilerOpeningHybrid

/-!
# Terminal measurement with the completed CHV bank retained

Each bank label selects the actual native terminal instrument. Its
terminal effect is a direct sum on the complete sender register. The
measured score is the sum of native scores on the original unnormalized
bank slices, for any untouched reference.
-/

namespace OwfCommit.CHVTerminalTrace

open ClassicalInteraction HeavyParentInstrument Matrix NativeSenderOpening
open CHVBlockwise ProverInstruments
open scoped Classical ComplexOrder Kronecker MatrixOrder ENNReal
noncomputable section

section Bank

variable {H : Type} [Fintype H] {d g r : ℕ}

/-- The fixed bank layout, with a native memory of dimension (d) in
each bank sector. Its inverse is the physical basis encoding. -/
def bankIndex (H : Type) [Fintype H] (d : ℕ) :
    Fin (d * Fintype.card H) ≃ Σ _ : H, Fin d :=
  finProdFinEquiv.symm.trans
    ((Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin H).symm).trans
      ((Equiv.prodComm _ _).trans (Equiv.sigmaEquivProd H (Fin d)).symm))

variable (index : Fin g ≃ Σ _ : H, Fin d)

/-- Read only a diagonal private-bank block. The reference coordinates
are untouched, and the block retains its Born mass. -/
def slice (ρ : JointOperator g r) (h : H) : JointOperator d r :=
  ρ.submatrix (fun p => (index.symm ⟨h,p.1⟩,p.2)) (fun p => (index.symm ⟨h,p.1⟩,p.2))

private def jointIndex : ((Fin d × Fin r) × H) ≃ (Fin g × Fin r) where
  toFun p := (index.symm ⟨p.2,p.1.1⟩,p.1.2)
  invFun p := (((index p.1).2,p.2),(index p.1).1)
  left_inv p := by simp
  right_inv p := by simp

private theorem branch_effect (I : Instrument Bool d) (b : Bool) (ρ : JointOperator d r) :
    (I.branch b ρ).trace = (extendReference d r (readEffect I b) * ρ).trace := by
  unfold readEffect
  rw [map_sum, Matrix.sum_mul, Matrix.trace_sum]
  unfold Instrument.branch
  rw [Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.trace_mul_cycle]
  congr 1
  let K := I.kraus b j
  change (K ⊗ₖ (1 : Operator r))ᴴ * (K ⊗ₖ (1 : Operator r)) * ρ =
    ((Kᴴ * K) ⊗ₖ (1 : Operator r)) * ρ
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul]

omit [Fintype H] in
private theorem join_ref_entry (E : H → Operator d) (h k : H) (a b : Fin d × Fin r) :
    extendReference g r (join index E) (index.symm ⟨h,a.1⟩,a.2)
      (index.symm ⟨k,b.1⟩,b.2) =
      if h = k then extendReference d r (E h) a b else 0 := by
  change ((join index E) ⊗ₖ (1 : Operator r)) (index.symm ⟨h,a.1⟩,a.2)
    (index.symm ⟨k,b.1⟩,b.2) = if h = k then (E h ⊗ₖ (1 : Operator r)) a b else 0
  simp only [Matrix.kronecker_apply, join, Matrix.submatrix_apply, Equiv.apply_symm_apply,
    Matrix.blockDiagonal'_apply]
  by_cases hh : h = k
  · subst k
    simp
  · simp [hh]

open private OwfCommit.CHVHistoryTrace.left_entry from OwfCommit.Extraction.CHV.HistoryTrace

/-- A block-controlled effect only tests the diagonal slices even if the
completed bank and reference are in coherent superposition. -/
theorem trace_join (E : H → Operator d) (ρ : JointOperator g r) :
    (extendReference g r (join index E) * ρ).trace =
      ∑ h, (extendReference d r (E h) * slice index ρ h).trace := by
  let e := jointIndex (r := r) index
  let B : H → JointOperator d r := fun h => extendReference d r (E h)
  let S := ρ.submatrix e e
  have hr : (extendReference g r (join index E)).submatrix e e = blockDiagonal B := by
    ext ⟨a,h⟩ ⟨b,k⟩ : 1
    exact (join_ref_entry index E h k a b).trans (Matrix.blockDiagonal_apply' B a h b k).symm
  calc
    _ = ((extendReference g r (join index E) * ρ).submatrix e e).trace :=
      (e.sum_comp (fun p => (extendReference g r (join index E) * ρ) p p)).symm
    _ = (blockDiagonal B * S).trace := by
      rw [← Matrix.submatrix_mul_equiv (extendReference g r (join index E)) ρ e e e, hr]
    _ = ∑ h, ∑ a : Fin d × Fin r, (blockDiagonal B * S) (a,h) (a,h) :=
      Fintype.sum_prod_type_right' (fun a h => (blockDiagonal B * S) (a,h) (a,h))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro h _
      apply Finset.sum_congr rfl
      intro a _
      exact OwfCommit.CHVHistoryTrace.left_entry B S a a h h

theorem false_effect (I : Instrument Bool d) : readEffect I false = 1-readEffect I true := by
  have hc : ∑ b, readEffect I b = 1 := I.complete
  rw [Fintype.sum_bool] at hc
  rw [← hc, add_sub_cancel_left]

/-- The terminal measurement on the complete padded sender is the
block-controlled original acceptance effect. Its state update is used
only at the final measurement. -/
def controlled (J : H → Instrument Bool d) : Instrument Bool g :=
  let E := join index (fun h => readEffect (J h) true)
  CompilerTarget.OpeningHybrid.instrument E
    (join_psd index _ fun h => readEffect_pos (J h) true)
    (by
      change (1-join index (fun h => readEffect (J h) true)).PosSemidef
      rw [← join_one index, ← join_sub]
      exact join_psd index _ fun h => readEffect_le_one (J h))

theorem controlled_effect (J : H → Instrument Bool d) (b : Bool) :
    readEffect (controlled index J) b = join index (fun h => readEffect (J h) b) := by
  have htrue : readEffect (controlled index J) true = join index (fun h => readEffect (J h) true) := by
    let E := join index (fun h => readEffect (J h) true)
    change (∑ _ : Fin 1, (CFC.sqrt E)ᴴ * CFC.sqrt E) = E
    rw [Fintype.sum_unique, (CFC.sqrt_nonneg E).posSemidef.1,
      CFC.sqrt_mul_sqrt_self _ (join_psd index _ fun h => readEffect_pos (J h) true).nonneg]
  cases b
  · rw [false_effect, htrue]
    simp_rw [false_effect, join_sub, join_one]
  · exact htrue

theorem controlled_trace (J : H → Instrument Bool d) (b : Bool) (ρ : JointOperator g r) :
    ((controlled index J).branch b ρ).trace = ∑ h, ((J h).branch b (slice index ρ h)).trace := by
  rw [branch_effect, controlled_effect, trace_join]
  exact Finset.sum_congr rfl fun h _ => (branch_effect (J h) b _).symm

/-- A completed-bank decoder selects a native test. Dead labels can be
removed from the accepting sum when the selected abort test rejects. -/
theorem controlled_stop_trace {S : Type} (J : Option S → Instrument Bool d)
    (stop : H → Option S) (ρ : JointOperator g r)
    (abort : ∀ σ : JointOperator d r, ((J none).branch true σ).trace = 0) :
    ((controlled index (J ∘ stop)).branch true ρ).trace =
      ∑ h, (stop h).elim 0 (fun s => ((J (some s)).branch true (slice index ρ h)).trace) := by
  rw [controlled_trace]
  apply Finset.sum_congr rfl
  intro h _
  change ((J (stop h)).branch true (slice index ρ h)).trace = _
  cases stop h with
  | none => exact abort _
  | some _ => rfl

end Bank

section Report

open SourceRootReadout SourceStopExecution
open private OwfCommit.SourceRootReadout.trace_unitReference from OwfCommit.Recording.SourceRootReadout

variable {d r : ℕ} {X : Type}

/-- Keep the original finite instrument and apply the public predicate
only to its report. This scores the original honest tail and any final
call without replacing their quantum operations. -/
def readGood (P : Program X d) (accept : X → Bool) : Instrument Bool d :=
  RecorderMarginals.readout P.instrument (accept ∘ P.report)

theorem trace_readGood (P : Program X d) (accept : X → Bool) (b : Bool)
    (ρ : JointOperator d r) :
    ((readGood P accept).branch b ρ).trace =
      ∑ p : P.Path, if accept (P.report p) = b then (P.instrument.branch p ρ).trace else 0 := by
  rw [readGood, RecorderMarginals.readout_branch, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : accept (P.report p) = b <;> simp [Function.comp_apply, h]

private theorem law_trace_real {Y : Type} [Fintype Y] (I : Instrument Y d) (z : Y)
    (ρ : State d) :
    (Quantum.law I ρ z).toReal = (I.branch z (unitReference ρ.density)).trace.re := by
  rw [Quantum.law_apply, unitReference_branch, OwfCommit.SourceRootReadout.trace_unitReference,
    ENNReal.toReal_ofReal]
  · rfl
  · exact (Complex.nonneg_iff.mp (Matrix.posSemidef_sum Finset.univ fun j _ =>
      ρ.positive.mul_mul_conjTranspose_same (I.kraus z j)).trace_nonneg).1

theorem law_readGood (P : Program X d) (accept : X → Bool) (ρ : State d) :
    Quantum.law (readGood P accept) ρ = (CHVJointOracle.labels P ρ).map accept := by
  ext b
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [law_trace_real, trace_readGood, Complex.re_sum]
  unfold CHVJointOracle.labels
  rw [P.run_labels, PMF.map_comp, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro p _
    by_cases h : accept (P.report p) = b
    · simp [Function.comp_apply, h, law_trace_real]
    · simp [Function.comp_apply, h, Ne.symm h]
  · intro p _
    split
    · exact (Quantum.law P.instrument ρ).apply_ne_top p
    · simp

end Report

section Native

open PublicHashKey OperationalPooledCHV CHVPrefixExecution CHVQueryStrategy
open SourceRootReadout SourceStopExecution
open private OwfCommit.CHVQueryStrategy.stopTest from OwfCommit.Extraction.CHV.QueryStrategy
open private OwfCommit.CHVOutputOracle.Memory from OwfCommit.Extraction.CHV.OutputOracle

attribute [local irreducible] ProtocolGrid.schedule
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {normal : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {accuracy b : ℕ}
  (X : Native I f n normal sign accuracy b)
  (c : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred n+1))
  {contexts : ℕ} (context : PMF (Fin contexts))

local notation "N₀" => X.recorder.circuit
local notation "Ctxt" => (Schedule (normal := normal) c j context).Context
local notation "Memory" => OwfCommit.CHVOutputOracle.Memory X c

/-- The native tail including the single original paired call and its
actual Good predicate. An absent stop goes straight to the abort report. -/
def terminal (v : Ctxt) (pick : Pick X) (memory : Memory) (stop : Option (Stop X)) :
    Instrument Bool (N₀).memory :=
  readGood (pairedAtStop X c j context (v.1,pick) memory stop)
    (OwfCommit.CHVQueryStrategy.stopTest X c j context v)

theorem terminal_law (v : Ctxt) (pick : Pick X) (memory : Memory) (stop : Option (Stop X))
    (ρ : State (N₀).memory) :
    Quantum.law (terminal X c j context v pick memory stop) ρ =
      observedAtStop X c j context v pick memory (stop,ρ) :=
  law_readGood _ _ ρ

theorem terminal_abort (v : Ctxt) (pick : Pick X) (memory : Memory) {ref : ℕ}
    (ρ : JointOperator (N₀).memory ref) :
    ((terminal X c j context v pick memory none).branch true ρ).trace = 0 := by
  rw [terminal, trace_readGood]
  exact Finset.sum_eq_zero fun p _ => by
    change (if (OwfCommit.CHVQueryStrategy.stopTest X c j context v) none = true
      then _ else _) = _
    rfl

end Native
end
end OwfCommit.CHVTerminalTrace
