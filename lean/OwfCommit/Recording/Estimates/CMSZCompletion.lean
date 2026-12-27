import OwfCommit.Recording.Estimates.UniformEstimateRepair
import OwfCommit.Recording.HeavySources.WorkspaceReflection

/-! Conjugate the actual bounded CMSZ cleanup into the forward frame.
The initialized columns determine the complete repair, also on histories
which return a state at the cutoff. -/
namespace OwfCommit.CMSZCompletion

open Matrix ClassicalInteraction RecorderInstrument SourceRootReadout ProverInstruments
open InstrumentComposition HeavySourceEstimate UniformEstimateRepair
open TrialDilation (init forward)
open scoped Classical Kronecker
noncomputable section

open private OwfCommit.RetainedWorkspace.unitReference_inj from OwfCommit.Simulation.RetainedWorkspace

section Transport

variable {a e : ℕ}

/-- Transport a possibly unnormalized density through a rectangular map. -/
def sandwich (K : Matrix (Fin e) (Fin a) ℂ) (ρ : Operator a) : Operator e :=
  K * ρ * Kᴴ

private theorem sandwich_sum {X : Type} [Fintype X] (K : Matrix (Fin e) (Fin a) ℂ)
    (ρ : X → Operator a) : sandwich K (∑ x, ρ x) = ∑ x, sandwich K (ρ x) := by
  simp only [sandwich,Matrix.mul_sum,Matrix.sum_mul]

private theorem sandwich_branch (K : Matrix (Fin e) (Fin a) ℂ) (P : Projection a) (Q : Projection e)
    (intertwines : K*P.op = Q.op*K) (b : Bool) (ρ : Operator a) :
    sandwich K (P.branch b ρ) = Q.branch b (sandwich K ρ) := by
  have forward : K * P.outcome b = Q.outcome b * K := by
    cases b
    · simp [Projection.outcome,Matrix.mul_sub,Matrix.sub_mul,intertwines]
    · exact intertwines
  have backward : P.outcome b * Kᴴ = Kᴴ * Q.outcome b := by
    simpa only [Matrix.conjTranspose_mul,Projection.outcome_adjoint] using congrArg Matrix.conjTranspose forward
  change K * (P.outcome b * ρ * P.outcome b) * Kᴴ = Q.outcome b * (K*ρ*Kᴴ) * Q.outcome b
  calc
    _ = (K*P.outcome b) * ρ * (P.outcome b*Kᴴ) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [forward,backward]; simp only [Matrix.mul_assoc]

private theorem op_thenBranch {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ}
    (I : Instrument X d) (J : X → Instrument Y d) (y : Y) (ρ : Operator d) :
    branchOperator (thenBranch I J) y ρ = ∑ x, branchOperator (J x) y (branchOperator I x ρ) := by
  apply OwfCommit.RetainedWorkspace.unitReference_inj
  rw [← unitReference_branch,thenBranch_branch]
  simp only [unitReference_branch]
  ext ⟨i,s⟩ ⟨j,t⟩ : 1
  simp [unitReference,Matrix.sum_apply]

private theorem op_idle {d : ℕ} (ρ : Operator d) :
    branchOperator (sample (PMF.pure ()) d) () ρ = ρ := by
  apply OwfCommit.RetainedWorkspace.unitReference_inj
  rw [← unitReference_branch,sample_branch]
  simp

/-- Every individual history of the actual alternating measurement
transports through an intertwiner for the two projections. -/
theorem alternation_transport (K : Matrix (Fin e) (Fin a) ℂ)
    (P Q : Projection a) (P' Q' : Projection e)
    (first : K*P.op = P'.op*K) (second : K*Q.op = Q'.op*K)
    (n : ℕ) (h : Fin n → Bool) (ρ : Operator a) :
    sandwich K (branchOperator (alternation n P Q) h ρ) =
      branchOperator (alternation n P' Q') h (sandwich K ρ) := by
  induction n generalizing P Q P' Q' ρ with
  | zero => simp [alternation_history,Alternating.history]
  | succ n ih =>
    rw [← Fin.cons_self_tail h,alternation_branch,alternation_branch,
      ih Q P Q' P' second first (Fin.tail h),sandwich_branch K P P' first]

/-- Cleanup transports on its actual early-stop and cutoff branches. -/
theorem cleanup_transport (K : Matrix (Fin e) (Fin a) ℂ)
    (P Q : Projection a) (P' Q' : Projection e)
    (first : K*P.op = P'.op*K) (second : K*Q.op = Q'.op*K)
    (fuel : ℕ) (done : Bool) (ρ : Operator a) :
    sandwich K (branchOperator (cleanup P Q fuel done) () ρ) =
      branchOperator (cleanup P' Q' fuel done) () (sandwich K ρ) := by
  induction fuel generalizing done ρ with
  | zero => simp only [cleanup,op_idle]
  | succ fuel ih =>
    cases done with
    | true => simp only [cleanup,op_idle]
    | false =>
      simp only [cleanup,op_thenBranch,Projection.instrument_branch,sandwich_sum]
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro c _
      rw [ih,sandwich_branch K Q Q' second,sandwich_branch K P P' first]

theorem restoreWork_transport (K : Matrix (Fin e) (Fin a) ℂ)
    (P Q : Projection a) (P' Q' : Projection e)
    (first : K*P.op = P'.op*K) (second : K*Q.op = Q'.op*K)
    (fuel : ℕ) (ρ : Operator a) :
    sandwich K (branchOperator (restoreWork P Q fuel) () ρ) =
      branchOperator (restoreWork P' Q' fuel) () (sandwich K ρ) := by
  simp only [restoreWork,op_thenBranch,Projection.instrument_branch,sandwich_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [cleanup_transport K Q P Q' P' second first,sandwich_branch K P P' first]

/-- An occupied window sector stays occupied on each sampled history
when its projector commutes with the two measured observables. -/
theorem alternation_sector (sector P Q : Projection a)
    (first : sector.op*P.op = P.op*sector.op) (second : sector.op*Q.op = Q.op*sector.op)
    (n : ℕ) (h : Fin n → Bool) (ρ : Operator a) (inside : sandwich sector.op ρ = ρ) :
    sandwich sector.op (branchOperator (alternation n P Q) h ρ) =
      branchOperator (alternation n P Q) h ρ := by
  rw [alternation_transport sector.op P Q P Q first second,inside]

/-- The selected window sector is also retained after merging all the
branches of the actual bounded repair. -/
theorem restoreWork_sector (sector P Q : Projection a)
    (first : sector.op*P.op = P.op*sector.op) (second : sector.op*Q.op = Q.op*sector.op)
    (fuel : ℕ) (ρ : Operator a) (inside : sandwich sector.op ρ = ρ) :
    sandwich sector.op (branchOperator (restoreWork P Q fuel) () ρ) =
      branchOperator (restoreWork P Q fuel) () ρ := by
  rw [restoreWork_transport sector.op P Q P Q first second,inside]

end Transport

section Completion

variable {d : ℕ} {Y : Type} [Fintype Y] (I : Instrument Y d)
private abbrev space := d * InstrumentDilation.workspace I

/-- The good test in the forward, recorded-label basis. -/
def labelTest (predicate : Y → Bool) : Projection (space I) :=
  ⟨TrialDilation.projector I predicate,TrialDilation.projector_hermitian I predicate,
    TrialDilation.projector_idempotent I predicate⟩

/-- A projection transported into the initialized range of an isometry. -/
def inRange {a e : ℕ} (K : Matrix (Fin e) (Fin a) ℂ) (iso : Kᴴ*K = 1)
    (P : Projection a) : Projection e where
  op := K*P.op*Kᴴ
  adjoint := by simp [Matrix.conjTranspose_mul,Matrix.mul_assoc,P.adjoint]
  idem := by
    calc
      _ = K * (P.op * (Kᴴ*K) * P.op) * Kᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [iso,Matrix.mul_one,P.idem]

private theorem forwardIso (U : unitaryGroup (Fin (space I)) ℂ) :
    ((U : Operator (space I))*init I)ᴴ * ((U : Operator (space I))*init I) = 1 := by
  have unit : (U : Operator (space I))ᴴ * (U : Operator (space I)) = 1 :=
    Unitary.coe_star_mul_self U
  calc
    _ = (init I)ᴴ * (((U : Operator (space I))ᴴ * (U : Operator (space I))) * init I) := by
      simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = _ := by rw [unit,Matrix.one_mul,init_iso]

private theorem good_intertwines (U : unitaryGroup (Fin (space I)) ℂ) (predicate : Y → Bool) :
    (U : Operator (space I)) * (pull U (labelTest I predicate)).op =
      (labelTest I predicate).op * (U : Operator (space I)) := by
  change (U : Operator (space I)) * ((U : Operator (space I))ᴴ * _ * (U : Operator (space I))) = _
  have unit : (U : Operator (space I)) * (U : Operator (space I))ᴴ = 1 :=
    Unitary.coe_mul_star_self U
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,unit,Matrix.one_mul]

private theorem observed_intertwines (U : unitaryGroup (Fin (space I)) ℂ) (P : Projection d)
    (E : Matrix (Fin (space I)) (Fin d) ℂ) (iso : Eᴴ*E = 1)
    (data : (U : Operator (space I)) * init I = E) :
    (U : Operator (space I)) * (observed I P).op = (inRange E iso P).op * (U : Operator (space I)) := by
  have cancel : Eᴴ * (U : Operator (space I)) = (init I)ᴴ := by
    have unit : (U : Operator (space I))ᴴ * (U : Operator (space I)) = 1 :=
      Unitary.coe_star_mul_self U
    rw [← data,Matrix.conjTranspose_mul,Matrix.mul_assoc,unit,Matrix.mul_one]
  change (U : Operator (space I)) * (init I * P.op * (init I)ᴴ) =
    (E * P.op * Eᴴ) * (U : Operator (space I))
  rw [Matrix.mul_assoc (E*P.op),cancel,← data]
  simp only [Matrix.mul_assoc]

private theorem op_gate {a : ℕ} (U : unitaryGroup (Fin a) ℂ) (ρ : Operator a) :
    branchOperator (applyGate U) () ρ = sandwich (U : Operator a) ρ := by
  change (∑ k : Fin 1, sandwich (U : Operator a) ρ) = _
  simp

/-- The actual finite repair with a supplied completion of the
initialized coherent estimator. -/
def repairWith (U : unitaryGroup (Fin (space I)) ℂ) (P : Projection d) (predicate : Y → Bool)
    (fuel : ℕ) : Instrument Bool d :=
  live (surround (OutputChannel.discard d (InstrumentDilation.workspace I)) (init I) (init_iso I)
    (thenBranch (restoreWork (pull U (labelTest I predicate)) (observed I P) fuel)
      (fun _ => applyGate U)))

theorem repair_eq (P : Projection d) (predicate : Y → Bool) (fuel : ℕ) :
    repair I P predicate fuel = repairWith I (forward I) P predicate fuel := rfl

/-- After the actual final forward gate, the full repair is determined
by the initialized isometry, including the post-repair density. -/
theorem repairWith_true (U : unitaryGroup (Fin (space I)) ℂ) (P : Projection d)
    (predicate : Y → Bool) (fuel : ℕ) (E : Matrix (Fin (space I)) (Fin d) ℂ) (iso : Eᴴ*E = 1)
    (data : (U : Operator (space I))*init I = E) (ρ : Operator d) :
    branchOperator (repairWith I U P predicate fuel) true ρ =
      (OutputChannel.discard d (InstrumentDilation.workspace I)).apply
        (branchOperator (restoreWork (labelTest I predicate) (inRange E iso P) fuel) () (sandwich E ρ)) := by
  change branchOperator (surround (OutputChannel.discard d (InstrumentDilation.workspace I))
    (init I) (init_iso I)
    (thenBranch (restoreWork (pull U (labelTest I predicate)) (observed I P) fuel)
      (fun _ => applyGate U))) () ρ = _
  rw [surround_branch,op_thenBranch,Fintype.sum_unique,op_gate,
    restoreWork_transport (U : Operator (space I)) (pull U (labelTest I predicate)) (observed I P)
      (labelTest I predicate) (inRange E iso P) (good_intertwines I U predicate)
      (observed_intertwines I U P E iso data)]
  congr 2
  change (U : Operator (space I)) * (init I * ρ * (init I)ᴴ) * (U : Operator (space I))ᴴ =
    E * ρ * Eᴴ
  rw [← data,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private theorem live_false (J : Instrument Unit d) (ρ : Operator d) :
    branchOperator (live J) false ρ = 0 := by
  change (∑ _ : Fin 0, _) = _
  simp

/-- Different unitary completions with the same initialized columns
have identical unnormalized output on every flag. -/
theorem completion_independent (U V : unitaryGroup (Fin (space I)) ℂ)
    (P : Projection d) (predicate : Y → Bool) (fuel : ℕ)
    (same : (U : Operator (space I))*init I = (V : Operator (space I))*init I)
    (b : Bool) (ρ : Operator d) :
    branchOperator (repairWith I U P predicate fuel) b ρ =
      branchOperator (repairWith I V P predicate fuel) b ρ := by
  cases b with
  | false => simp only [repairWith,live_false]
  | true =>
    let E := (U : Operator (space I))*init I
    have iso : Eᴴ*E = 1 := forwardIso I U
    exact (repairWith_true I U P predicate fuel E iso rfl ρ).trans
      (repairWith_true I V P predicate fuel E iso same.symm ρ).symm

/-- The initialized isometry carries a source sector into the selected
forward sector on both sides of an unnormalized density. -/
theorem initialized_sector {e : ℕ} (S : Projection d) (R : Projection e)
    (E : Matrix (Fin e) (Fin d) ℂ) (intertwines : R.op*E = E*S.op)
    (ρ : Operator d) (inside : sandwich S.op ρ = ρ) :
    sandwich R.op (sandwich E ρ) = sandwich E ρ := by
  have adj : Eᴴ*R.op = S.op*Eᴴ := by
    simpa only [Matrix.conjTranspose_mul,R.adjoint,S.adjoint] using
      congrArg Matrix.conjTranspose intertwines
  calc
    _ = (R.op*E) * ρ * (Eᴴ*R.op) := by simp only [sandwich,R.adjoint,Matrix.mul_assoc]
    _ = sandwich E (sandwich S.op ρ) := by
      rw [intertwines,adj]
      simp only [sandwich,S.adjoint,Matrix.mul_assoc]
    _ = _ := by rw [inside]

/-- The rotated observed projection is local whenever its original
projector is local and the initialized isometry intertwines the sectors. -/
theorem inRange_commutes {e : ℕ} (S P : Projection d) (R : Projection e)
    (E : Matrix (Fin e) (Fin d) ℂ) (iso : Eᴴ*E = 1)
    (intertwines : R.op*E = E*S.op) (observedLocal : S.op*P.op = P.op*S.op) :
    R.op*(inRange E iso P).op = (inRange E iso P).op*R.op := by
  have adj : Eᴴ*R.op = S.op*Eᴴ := by
    simpa only [Matrix.conjTranspose_mul,R.adjoint,S.adjoint] using
      congrArg Matrix.conjTranspose intertwines
  change R.op * (E*P.op*Eᴴ) = (E*P.op*Eᴴ) * R.op
  calc
    _ = (R.op*E)*P.op*Eᴴ := by simp only [Matrix.mul_assoc]
    _ = E*(S.op*P.op)*Eᴴ := by rw [intertwines,Matrix.mul_assoc E S.op]
    _ = E*(P.op*S.op)*Eᴴ := by rw [observedLocal]
    _ = E*P.op*(S.op*Eᴴ) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [← adj]; simp only [Matrix.mul_assoc]

open HeavyWorkspaceSender (Layout)

private abbrev layout := Layout.product d (InstrumentDilation.workspace I)

/-- Carry a sector test on the original data register through the
coherent estimator's workspace. -/
def widen (S : Projection d) : Projection (space I) where
  op := (layout I).extend (layout I) S.op
  adjoint := (Layout.extend_adj (layout I) (layout I) S.op).trans
    (congrArg ((layout I).extend (layout I)) S.adjoint)
  idem := (Layout.extend_mul (layout I) (layout I) (layout I) S.op S.op).symm.trans
    (congrArg ((layout I).extend (layout I)) S.idem)

private theorem widen_entry (S : Projection d) (a b : Fin d) (r t : InstrumentDilation.Record I) :
    (widen I S).op (InstrumentDilation.coordinate I (a,r)) (InstrumentDilation.coordinate I (b,t)) =
      if r = t then S.op a b else 0 := by
  rw [show InstrumentDilation.coordinate I (a,r) =
    (layout I).coordinates.symm (a,InstrumentDilation.index I r) from rfl,
    show InstrumentDilation.coordinate I (b,t) =
    (layout I).coordinates.symm (b,InstrumentDilation.index I t) from rfl]
  change (layout I).extend (layout I) S.op _ _ = _
  rw [Layout.extend_entry]
  simp only [Equiv.apply_eq_iff_eq]

/-- The recorded label test acts only on the estimator workspace. -/
theorem labelTest_commutes (S : Projection d) (predicate : Y → Bool) :
    (widen I S).op*(labelTest I predicate).op = (labelTest I predicate).op*(widen I S).op := by
  ext i j : 1
  obtain ⟨⟨a,r⟩,rfl⟩ := (InstrumentDilation.coordinate I).surjective i
  obtain ⟨⟨b,t⟩,rfl⟩ := (InstrumentDilation.coordinate I).surjective j
  simp only [labelTest,TrialDilation.projector,EdgeDephasing.selectionProjector,
    Matrix.mul_diagonal,Matrix.diagonal_mul,widen_entry,TrialDilation.readLabel,
    Equiv.symm_apply_apply]
  by_cases same : r = t
  · subst t
    simp [mul_comm]
  · simp [same]

/-- Commutation on the implemented Kraus maps determines locality of
the initialized estimator, without a condition on the completion. -/
theorem embed_intertwines (S : Projection d)
    (krausLocal : ∀ y k, S.op*I.kraus y k = I.kraus y k*S.op) :
    (widen I S).op*InstrumentDilation.embed I = InstrumentDilation.embed I*S.op := by
  ext i j : 1
  obtain ⟨⟨a,r⟩,rfl⟩ := (InstrumentDilation.coordinate I).surjective i
  rw [Matrix.mul_apply, ← (InstrumentDilation.coordinate I).sum_comp, Fintype.sum_prod_type,
    Matrix.mul_apply]
  simp only [widen_entry,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    InstrumentDilation.embed_coordinate]
  cases r with
  | none => simp
  | some r =>
    simpa only [Matrix.mul_apply] using
      (congrArg (fun M : Operator d => M a j) (krausLocal r.1 r.2))

private theorem discard_widen (S : Projection d) (ρ : Operator (space I)) :
    (OutputChannel.discard d (InstrumentDilation.workspace I)).apply (sandwich (widen I S).op ρ) =
      sandwich S.op ((OutputChannel.discard d (InstrumentDilation.workspace I)).apply ρ) := by
  have reduce (σ : Operator (space I)) :
      (OutputChannel.discard d (InstrumentDilation.workspace I)).apply σ = (layout I).reduce σ := by
    ext a b : 1
    exact OutputChannel.discard_apply_entry σ a b
  rw [reduce,reduce]
  exact Layout.reduce_conjugate (layout I) (layout I) S.op ρ

/-- The actual repair output stays in the selected data window if the
estimator's Kraus maps and the observed projection commute with its
test. It works for every cutoff and every initialized input in the window. -/
theorem repair_sector (S P : Projection d) (predicate : Y → Bool) (fuel : ℕ)
    (krausLocal : ∀ y k, S.op*I.kraus y k = I.kraus y k*S.op)
    (observedLocal : S.op*P.op = P.op*S.op) (ρ : Operator d)
    (inside : sandwich S.op ρ = ρ) :
    sandwich S.op (branchOperator (repair I P predicate fuel) true ρ) =
      branchOperator (repair I P predicate fuel) true ρ := by
  have iso := InstrumentDilation.embed_isometry I
  have intertwines := embed_intertwines I S krausLocal
  rw [repair_eq,repairWith_true I (forward I) P predicate fuel (InstrumentDilation.embed I)
    iso (TrialDilation.forward_initialized I), ← discard_widen I S,
    restoreWork_sector (widen I S) (labelTest I predicate) (inRange (InstrumentDilation.embed I) iso P)
      (labelTest_commutes I S predicate)
      (inRange_commutes S P (widen I S) (InstrumentDilation.embed I) iso intertwines observedLocal)
      fuel (sandwich (InstrumentDilation.embed I) ρ)
      (initialized_sector S (widen I S) (InstrumentDilation.embed I) intertwines ρ inside)]

end Completion

section Spectator

open HeavyWorkspaceSender (Layout instrument)

variable {a w : ℕ} (A : Layout a w)

/-- A sector of a spectator register in the actual retained-workspace layout. -/
def spectator (S : Projection w) : Projection A.dim where
  op := ((1 : Operator a) ⊗ₖ S.op).submatrix A.coordinates A.coordinates
  adjoint := by
    simp only [Matrix.conjTranspose_submatrix,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,S.adjoint]
  idem := by
    simp only [Matrix.submatrix_mul_equiv,← Matrix.mul_kronecker_mul,Matrix.one_mul,S.idem]

/-- Extend the physical observed-value projector on the active data
while keeping the spectator untouched. -/
def extendProjector (P : Projection a) : Projection A.dim where
  op := A.extend A P.op
  adjoint := (Layout.extend_adj A A P.op).trans (congrArg (A.extend A) P.adjoint)
  idem := (Layout.extend_mul A A A P.op P.op).symm.trans (congrArg (A.extend A) P.idem)

theorem spectator_commutes (S : Projection w) (K : Operator a) :
    (spectator A S).op * A.extend A K = A.extend A K * (spectator A S).op := by
  simp only [spectator,Layout.extend,Matrix.submatrix_mul_equiv,← Matrix.mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one]

/-- For a physical repair lifted over a retained-workspace layout, the
canonical completion preserves every spectator sector. The data
and spectator may initially be correlated within the sector. -/
theorem lifted_repair_sector {Y : Type} [Fintype Y] (I : Instrument Y a) (S : Projection w)
    (P : Projection a) (predicate : Y → Bool) (fuel : ℕ) (ρ : Operator A.dim)
    (inside : sandwich (spectator A S).op ρ = ρ) :
    sandwich (spectator A S).op
        (branchOperator (repair (instrument A I) (extendProjector A P) predicate fuel) true ρ) =
      branchOperator (repair (instrument A I) (extendProjector A P) predicate fuel) true ρ :=
  repair_sector (instrument A I) (spectator A S) (extendProjector A P) predicate fuel
    (fun y k => spectator_commutes A S (I.kraus y k)) (spectator_commutes A S P.op) ρ inside

open private OwfCommit.GroupedRepair.select from OwfCommit.Recording.GroupedRepair

private theorem projection_extensional {s : ℕ} {P Q : Projection s} (h : P.op = Q.op) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

/-- The actual rotate, decode, and reverse damage test lifts when the
physical decoder reads the active register only. -/
theorem damage_lift {Y : Type} [Fintype Y] (U : unitaryGroup (Fin a) ℂ)
    (read : Fin a → Y) (y : Y) :
    extendProjector A (damage U read y) =
      damage (HeavyWorkspaceReflection.unitary A U) (fun x => read (A.coordinates x).1) y := by
  have selection : A.extend A (OwfCommit.GroupedRepair.select read y) =
      OwfCommit.GroupedRepair.select (fun x => read (A.coordinates x).1) y := by
    simpa only [OwfCommit.GroupedRepair.select,EdgeDephasing.selectionProjector,decide_eq_true_eq] using
      HeavyWorkspaceReflection.selection_layout A (fun i => decide (read i = y))
  apply projection_extensional
  change A.extend A ((U : Operator a)ᴴ * OwfCommit.GroupedRepair.select read y * (U : Operator a)) =
    (A.extend A (U : Operator a))ᴴ * OwfCommit.GroupedRepair.select (fun x => read (A.coordinates x).1) y *
      A.extend A (U : Operator a)
  rw [Layout.extend_mul A A A,Layout.extend_mul A A A,← Layout.extend_adj,selection]

end Spectator

end
end OwfCommit.CMSZCompletion
