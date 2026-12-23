import V19CHVIdealStrategy
import V19CHVRetainAncilla

/-! Full-space CHV node with the native row work register. The response
bit is a fixed binary projective read on the common space. Record and
Rewind use spectral operators on this whole space, and a switching
node keeps it until both operations have finished. -/
namespace OwfCommit.V19CHVFullSpaceNode

open ClassicalInteraction InteractiveHashing Matrix ProverInstruments RewindCircuit
open V19HeavyParentInstrument
open scoped Classical ComplexOrder MatrixOrder Kronecker
noncomputable section

open private OwfCommit.V19CHVSourceInput.reportMap from V19CHVSourceInput
open private OwfCommit.V19CHVQueryExecution.includeBasis OwfCommit.V19CHVQueryExecution.include_isometry
  from V19CHVQueryExecution
open private OwfCommit.V19CHVIdealStrategy.fineEffect OwfCommit.V19CHVIdealStrategy.stepKraus
  OwfCommit.V19CHVIdealStrategy.weight OwfCommit.V19CHVIdealStrategy.count OwfCommit.V19CHVIdealStrategy.count_pos
  OwfCommit.V19CHVIdealStrategy.binaryParseval OwfCommit.V19CHVIdealStrategy.rewindReport from V19CHVIdealStrategy

variable {w d : ℕ} {Q : Type} (P : Bits w → Program (Option (Bool × Q)) d)

local instance (w : ℕ) : DecidableEq (Bits w) := Classical.decEq _

abbrev Workspace := V19CHVQueryExecution.Workspace P
abbrev workspaceDim := Fintype.card (Workspace P)
abbrev dim := d * workspaceDim P

def layout : V19CHVQueryExecution.Sender P ≃ Fin (dim P) :=
  (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin (Workspace P))).trans finProdFinEquiv

def basis (i : Fin d) (s : Workspace P) : Fin (dim P) := layout P (i,s)

def gate (h : Bits w) : Operator (dim P) :=
  (V19CHVQueryExecution.gate P h).submatrix (layout P).symm (layout P).symm

theorem gate_gram (h : Bits w) : (gate P h)ᴴ * gate P h = 1 := by
  rw [gate,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
    V19CHVQueryExecution.gate_gram]
  ext i j : 1
  by_cases hij : i = j
  · subst j
    simp
  · simp [hij,((layout P).symm.injective.ne hij)]

theorem gate_cogram (h : Bits w) : gate P h * (gate P h)ᴴ = 1 := by
  rw [gate,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
    V19CHVQueryExecution.gate_cogram]
  ext i j : 1
  by_cases hij : i = j
  · subst j
    simp
  · simp [hij,((layout P).symm.injective.ne hij)]

def initRegister : Matrix (Fin (dim P)) (Fin d) ℂ :=
  (V19CHVQueryExecution.origin P).submatrix (layout P).symm id

theorem initialize_isometry : (initRegister P)ᴴ * initRegister P = 1 := by
  rw [initRegister,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]
  have h : (V19CHVQueryExecution.origin P)ᴴ * V19CHVQueryExecution.origin P = 1 :=
    OwfCommit.V19CHVQueryExecution.include_isometry _
  rw [h]
  rfl

/-- On blank input the full gate has exactly the original native Kraus
columns. Outside the blank it uses that same full unitary completion. -/
theorem gate_initialized (h : Bits w) : gate P h * initRegister P =
    (OwfCommit.V19CHVQueryExecution.includeBasis (V19CHVQueryExecution.place P h) *
      InstrumentDilation.embed (P h).instrument).submatrix (layout P).symm id := by
  rw [gate,initRegister,Matrix.submatrix_mul_equiv,V19CHVQueryExecution.gate_initialized]

private theorem place_coord (h : Bits w) (i : Fin d) (p : InstrumentDilation.Record (P h).instrument) :
    V19CHVQueryExecution.place P h (InstrumentDilation.coordinate (P h).instrument (i,p)) =
      (i,p.map (fun z => ⟨h,z⟩)) := by
  simp only [V19CHVQueryExecution.place,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,
    Equiv.symm_apply_apply]
  rfl

/-- The initialized honest gate has the exact native fine Kraus slices. -/
theorem initializedEntry (h : Bits w) (i j : Fin d) (p : InstrumentDilation.Record (P h).instrument) :
    (gate P h * initRegister P) (basis P i (p.map fun z => ⟨h,z⟩)) j =
      match p with
      | none => 0
      | some z => (P h).instrument.kraus z.1 z.2 i j := by
  rw [gate_initialized,basis,Matrix.submatrix_apply,Equiv.symm_apply_apply,id_eq,Matrix.mul_apply]
  let a := InstrumentDilation.coordinate (P h).instrument (i,p)
  have hv (b : Fin (d * InstrumentDilation.workspace (P h).instrument)) :
      (i,p.map (fun z => ⟨h,z⟩)) = V19CHVQueryExecution.place P h b ↔ b = a := by
    rw [← place_coord P h i p]
    exact ⟨fun k => ((V19CHVQueryExecution.place P h).injective k).symm,
      fun k => congrArg (V19CHVQueryExecution.place P h) k.symm⟩
  change ∑ b : Fin (d * InstrumentDilation.workspace (P h).instrument),
    (if (i,p.map (fun z => ⟨h,z⟩)) = V19CHVQueryExecution.place P h b then (1 : ℂ) else 0) *
      InstrumentDilation.embed (P h).instrument b j = _
  simp_rw [hv,ite_mul,one_mul,zero_mul]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  convert InstrumentDilation.embed_coordinate (P h).instrument i j p using 1
  cases p <;> rfl

theorem initializedForeign (h g : Bits w) (foreign : g ≠ h) (i j : Fin d)
    (p : Σ o : (P g).Path, Fin ((P g).instrument.rank o)) :
    (gate P h * initRegister P) (basis P i (some ⟨g,p⟩)) j = 0 := by
  rw [gate_initialized,basis,Matrix.submatrix_apply,Equiv.symm_apply_apply,id_eq,Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro b _
  let e := InstrumentDilation.coordinate (P h).instrument
  obtain ⟨⟨u,r⟩,rfl⟩ := e.surjective b
  change (if (i,some ⟨g,p⟩) = V19CHVQueryExecution.place P h (e (u,r)) then (1 : ℂ) else 0) * _ = _
  rw [place_coord]
  cases r with
  | none => simp
  | some s =>
    have nh : ((i,some ⟨g,p⟩) : V19CHVQueryExecution.Sender P) ≠ (u,some ⟨h,s⟩) := fun eq =>
      foreign (congrArg Sigma.fst (Option.some.inj (congrArg Prod.snd eq)))
    simp only [Option.map_some,nh,ite_false,zero_mul]

def binary (s : Workspace P) : Bool := ((V19CHVQueryExecution.outcome P s).map Prod.fst).getD false

/-- The binary marker is fixed across rows. A separate live marker
requires the tag to belong to the current row before reporting control. -/
def liveControl (h : Bits w) : Workspace P → Option Q
  | none => none
  | some a => if a.1 = h then ((P a.1).report a.2.1).map Prod.snd else none

@[simp] theorem liveControl_foreign (h g : Bits w) (foreign : g ≠ h)
    (a : (P g).Path) (i : Fin ((P g).instrument.rank a)) :
    liveControl P h (some ⟨g,a,i⟩) = none := by simp [liveControl,foreign]

@[simp] theorem liveControl_current (h : Bits w) (a : (P h).Path) (i : Fin ((P h).instrument.rank a)) :
    liveControl P h (some ⟨h,a,i⟩) = ((P h).report a).map Prod.snd := by simp [liveControl]

def select (s : Workspace P) : Operator (dim P) :=
  Matrix.diagonal fun x => if ((layout P).symm x).2 = s then 1 else 0

def binaryProjector (b : Bool) : Operator (dim P) :=
  Matrix.diagonal fun x => if binary P ((layout P).symm x).2 = b then 1 else 0

private theorem select_gram (s : Workspace P) : (select P s)ᴴ * select P s = select P s := by
  unfold select
  rw [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  by_cases e : ((layout P).symm x).2 = s <;> simp [e]

private theorem select_sum : (∑ s : Workspace P, select P s) = 1 := by
  ext x y : 1
  by_cases e : x = y
  · subst y
    simp [select,Matrix.sum_apply]
  · simp [select,Matrix.sum_apply,Matrix.diagonal_apply_ne _ e,Matrix.one_apply_ne e]

private theorem select_binary_sum (b : Bool) :
    (∑ s : Workspace P, if binary P s = b then select P s else 0) = binaryProjector P b := by
  ext x y : 1
  by_cases e : x = y
  · subst y
    simp only [Matrix.sum_apply,select,binaryProjector,Matrix.diagonal_apply_eq,apply_ite]
    rw [Finset.sum_eq_single_of_mem ((layout P).symm x).2 (Finset.mem_univ _)]
    · by_cases h : binary P ((layout P).symm x).2 = b <;> simp [h]
    · intro s _ other
      by_cases h : binary P s = b <;> simp [Ne.symm other,h]
  · rw [binaryProjector,Matrix.diagonal_apply_ne _ e,Matrix.sum_apply]
    exact Finset.sum_eq_zero fun s _ => by
      by_cases h : binary P s = b <;> simp [h,select,Matrix.diagonal_apply_ne _ e]

def rowInstrument (h : Bits w) : Instrument (Workspace P) (dim P) where
  rank _ := 1
  kraus s _ := select P s * gate P h
  complete := by
    simp only [Fintype.sum_unique,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    calc
      _ = (gate P h)ᴴ * (∑ s : Workspace P, (select P s)ᴴ * select P s) * gate P h := by
        simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
      _ = 1 := by simp only [select_gram,select_sum,Matrix.mul_one,gate_gram]

/-- The inner report always has a bit, including off-row padding. Its
optional control is consumed only by the final live/abort decoder. -/
def rows (h : Bits w) : Program (Option (Bool × Option Q)) (dim P) :=
  OwfCommit.V19CHVSourceInput.reportMap (Program.ofInstrument (rowInstrument P h))
    (fun s => some (binary P s,liveControl P h s))

/-- The effect in both CHV square roots is precisely the pullback of the
fixed binary projector by the full row gate. -/
theorem effect_full (h : Bits w) (b : Bool) :
    V19CHVIdealStrategy.effect (rows P) h b = (gate P h)ᴴ * binaryProjector P b * gate P h := by
  have hbit (s : Workspace P) : V19CHVIdealStrategy.bit (rows P) h s = binary P s := rfl
  have fine (s : Workspace P) : OwfCommit.V19CHVIdealStrategy.fineEffect (rows P) h s =
      (gate P h)ᴴ * select P s * gate P h := by
    change (∑ _ : Fin 1, (select P s * gate P h)ᴴ * (select P s * gate P h)) = _
    rw [Fintype.sum_unique,Matrix.conjTranspose_mul]
    calc
      _ = (gate P h)ᴴ * ((select P s)ᴴ * select P s) * gate P h := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [select_gram]
  rw [V19CHVIdealStrategy.effect]
  change (∑ s : Workspace P, if V19CHVIdealStrategy.bit (rows P) h s = b then
    OwfCommit.V19CHVIdealStrategy.fineEffect (rows P) h s else 0) = _
  simp_rw [hbit,fine,← select_binary_sum P b,Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hit : binary P s = b <;> simp [hit]

theorem binary_idempotent (b : Bool) : binaryProjector P b * binaryProjector P b = binaryProjector P b := by
  unfold binaryProjector
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  split <;> simp

theorem effect_idempotent (h : Bits w) (b : Bool) :
    V19CHVIdealStrategy.effect (rows P) h b * V19CHVIdealStrategy.effect (rows P) h b =
      V19CHVIdealStrategy.effect (rows P) h b := by
  rw [effect_full]
  calc
    _ = (gate P h)ᴴ * (binaryProjector P b * (gate P h * (gate P h)ᴴ) * binaryProjector P b) *
      gate P h := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [gate_cogram,Matrix.mul_one,binary_idempotent]

theorem signed_square (h : Bits w) : (V19CHVIdealStrategy.signedEffect (rows P) h)^2 = 1 := by
  let E := V19CHVIdealStrategy.effect (rows P) h false
  have idem : E*E = E := effect_idempotent P h false
  change (E+E-1)^2 = 1
  calc
    _ = 1 + ((E*E-E)+(E*E-E)+(E*E-E)+(E*E-E)) := by noncomm_ring
    _ = _ := by simp [idem]

/-- The full signed rows are involutions, so the paper's Fourier bound
is an equality here. -/
theorem bias_parseval_eq :
    (∑ y, (V19CHVIdealStrategy.bias (rows P) y)^2) = (1/2 : ℝ) • (1 : Operator (dim P)) := by
  let N := (Fintype.card (Bits w) : ℝ)
  let s := (2*N)⁻¹
  have hN : 0 < N := OwfCommit.V19CHVIdealStrategy.count_pos w
  have scale : s*s*(2*N)*N = (1/2:ℝ) := by
    dsimp [s]
    field_simp [hN.ne']
  simp_rw [V19CHVIdealStrategy.bias_fourier, pow_two, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [← Finset.smul_sum]
  simp_rw [← pow_two]
  rw [OwfCommit.V19CHVIdealStrategy.binaryParseval w,smul_smul]
  simp_rw [signed_square P]
  rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  change (s^2*(2*N)*N) • (1 : Operator (dim P)) = _
  rw [pow_two,scale]

variable (η : ℝ) (ηpos : 0 < η) (ηupper : η ≤ 1/2)

abbrev rewindNormalization (y : Bits (w+1)) := (CFC.sqrt (V19CHVIdealStrategy.coinGram (rows P) η y))⁻¹

/-- Eq. (13) on the full workspace, before decoding and discarding the
retained live or invalid path. No compression occurs in the inverse root. -/
theorem rewind_kraus (y : Bits (w+1)) (h : Bits w) (s : Workspace P) (i : Fin 1)
    (compatible : binary P s = V19CHVIdealStrategy.want y h) :
    (V19CHVIdealStrategy.rewindInstrument (rows P) η ηpos ηupper y).kraus ⟨h,false,s⟩ i =
      (Real.sqrt ((1-η) / (Fintype.card (Bits w) : ℝ)) • (select P s * gate P h)) *
        rewindNormalization P η y := by
  change OwfCommit.V19CHVIdealStrategy.stepKraus (rows P) η y ⟨h,false,s⟩ i *
    rewindNormalization P η y = _
  have bit : V19CHVIdealStrategy.bit (rows P) h s = binary P s := rfl
  simp only [OwfCommit.V19CHVIdealStrategy.stepKraus,bit,compatible,Bool.xor_false,ite_true,
    OwfCommit.V19CHVIdealStrategy.weight,Bool.false_eq_true,ite_false]
  rfl

abbrev record := V19CHVIdealStrategy.record (rows P) η ηpos ηupper

theorem record_kraus (y : Bits (w+1)) (i : Fin 1) :
    (record P η ηpos ηupper).instrument.kraus (some y) i =
      (Real.sqrt 2)⁻¹ • (1 - CFC.sqrt ((2:ℝ) • V19CHVIdealStrategy.coinGram (rows P) η y)) := by
  change V19CHVIdealStrategy.recordSuccess (V19CHVIdealStrategy.bias (rows P) y) (1-2*η) = _
  rw [V19CHVIdealStrategy.recordSuccess,V19CHVIdealStrategy.doubledGram]

private def getLive : Option (Bits w × Bool × Option Q) → Option (Bits w × Bool × Q)
  | some (h,b,some q) => some (h,b,q)
  | _ => none

private def getSwitched : Option (Bits w × Bool × Option Q × Bits (w+1)) → Option (Bits w × Bool × Q × Bits (w+1))
  | some (h,b,some q,z) => some (h,b,q,z)
  | _ => none

def rewind (y : Bits (w+1)) : Program (Option (Bits w × Bool × Q)) (dim P) :=
  OwfCommit.V19CHVSourceInput.reportMap (V19CHVIdealStrategy.rewind (rows P) η ηpos ηupper y) getLive

theorem rewind_foreign (y : Bits (w+1)) (h g : Bits w) (foreign : g ≠ h)
    (a : (P g).Path) (i : Fin ((P g).instrument.rank a)) :
    (rewind P η ηpos ηupper y).report ⟨h,false,some ⟨g,a,i⟩⟩ = none := by
  change getLive (OwfCommit.V19CHVIdealStrategy.rewindReport (rows P) ⟨h,false,some ⟨g,a,i⟩⟩) = none
  change getLive (some (h,binary P (some ⟨g,a,i⟩),liveControl P h (some ⟨g,a,i⟩))) = none
  simp [getLive,foreign]

/-- The recorded label selects the rewind while the entire current row
workspace remains present. Decode the live control only afterwards. -/
def switch : Program (Option (Bits w × Bool × Q × Bits (w+1))) (dim P) :=
  OwfCommit.V19CHVSourceInput.reportMap (V19CHVIdealStrategy.recordThenRewind (rows P) η ηpos ηupper) getSwitched

theorem switch_record_abort : (switch P η ηpos ηupper).report ⟨none,()⟩ = none := rfl

theorem switch_branch (z : Bits (w+1)) (a : (rewind P η ηpos ηupper z).Path) {r : ℕ}
    (ρ : JointOperator (dim P) r) :
    (switch P η ηpos ηupper).instrument.branch ⟨some z,a⟩ ρ =
      (rewind P η ηpos ηupper z).instrument.branch a ((record P η ηpos ηupper).instrument.branch (some z) ρ) :=
  V19CHVIdealStrategy.recordThenRewind_branch (rows P) η ηpos ηupper z a ρ

/-- Allocate the fresh workspace once, and trace only that workspace
after the entire node. The finite path and its report are unchanged. -/
def finishRow {X : Type} (S : Program X (dim P)) : Program X d where
  Path := S.Path
  pathFintype := S.pathFintype
  instrument := V19CHVRetainAncilla.instrument (initRegister P) (initialize_isometry P)
    (OutputChannel.discard d (workspaceDim P)) S.instrument
  report := S.report

theorem finishRow_branch {X : Type} (S : Program X (dim P)) (a : S.Path) {r : ℕ} (ρ : JointOperator d r) :
    (finishRow P S).instrument.branch a ρ =
      V19CHVRetainAncilla.discardRef (OutputChannel.discard d (workspaceDim P))
        (S.instrument.branch a (V19CHVRetainAncilla.embedInput (initRegister P) ρ)) :=
  V19CHVRetainAncilla.branch (J := initRegister P) (isometry := initialize_isometry P)
    (D := OutputChannel.discard d (workspaceDim P)) (I := S.instrument) a ρ

theorem finishSwitch_branch (z : Bits (w+1)) (a : (rewind P η ηpos ηupper z).Path) {r : ℕ}
    (ρ : JointOperator d r) :
    (finishRow P (switch P η ηpos ηupper)).instrument.branch ⟨some z,a⟩ ρ =
      V19CHVRetainAncilla.discardRef (OutputChannel.discard d (workspaceDim P))
        ((rewind P η ηpos ηupper z).instrument.branch a
          ((record P η ηpos ηupper).instrument.branch (some z)
            (V19CHVRetainAncilla.embedInput (initRegister P) ρ))) := by
  exact (finishRow_branch P (switch P η ηpos ηupper) ⟨some z,a⟩ ρ).trans
    (congrArg (V19CHVRetainAncilla.discardRef (OutputChannel.discard d (workspaceDim P)))
      (switch_branch P η ηpos ηupper z a (V19CHVRetainAncilla.embedInput (initRegister P) ρ)))

theorem finishRewind_branch (y : Bits (w+1)) (a : (rewind P η ηpos ηupper y).Path) {r : ℕ}
    (ρ : JointOperator d r) :
    (finishRow P (rewind P η ηpos ηupper y)).instrument.branch a ρ =
      V19CHVRetainAncilla.discardRef (OutputChannel.discard d (workspaceDim P))
        ((rewind P η ηpos ηupper y).instrument.branch a
          (V19CHVRetainAncilla.embedInput (initRegister P) ρ)) :=
  finishRow_branch P _ a ρ

private abbrev workspaceIndex := Fintype.equivFin (Workspace P)

private theorem discard_left {e : ℕ} (s : Workspace P) (A : Matrix (Fin (dim P)) (Fin e) ℂ) :
    (OutputChannel.discard d (workspaceDim P)).kraus (workspaceIndex P s) * A =
      A.submatrix (fun i => basis P i s) id := by
  ext i j : 1
  rw [Matrix.mul_apply]
  change (∑ k : Fin (dim P), (if k = basis P i s then (1:ℂ) else 0) * A k j) = A (basis P i s) j
  simp [ite_mul]

private theorem select_left {e : ℕ} (s t : Workspace P) (A : Matrix (Fin (dim P)) (Fin e) ℂ) :
    (select P s * A).submatrix (fun i => basis P i t) id =
      if t = s then A.submatrix (fun i => basis P i t) id else 0 := by
  ext i j : 1
  simp only [Matrix.submatrix_apply,select,Matrix.diagonal_mul,basis,
    Equiv.symm_apply_apply]
  split <;> simp

theorem honest_traced_kraus (h : Bits w) (s t : Workspace P) :
    (finishRow P (rows P h)).instrument.kraus s (finProdFinEquiv ((0:Fin 1),workspaceIndex P t)) =
      if t = s then (gate P h * initRegister P).submatrix (fun i => basis P i t) id else 0 := by
  let i : Fin (1*workspaceDim P) := finProdFinEquiv ((0:Fin 1),workspaceIndex P t)
  change (OutputChannel.discard d (workspaceDim P)).kraus (finProdFinEquiv.symm i).2 *
    (select P s * gate P h) * initRegister P = _
  rw [show finProdFinEquiv.symm i = ((0:Fin 1),workspaceIndex P t) from finProdFinEquiv.symm_apply_apply _]
  rw [Matrix.mul_assoc,Matrix.mul_assoc (select P s),discard_left,select_left]

/-- Blank initialization, row execution, and workspace discard preserve
each original native Kraus matrix. The live test is performed on its tag. -/
theorem honest_current_kraus (h : Bits w) (a : (P h).Path) (k : Fin ((P h).instrument.rank a)) :
    let s : Workspace P := some ⟨h,a,k⟩
    (finishRow P (rows P h)).instrument.kraus s (finProdFinEquiv ((0:Fin 1),workspaceIndex P s)) =
      (P h).instrument.kraus a k := by
  dsimp only
  rw [honest_traced_kraus,ite_eq_left rfl]
  ext i j : 1
  exact initializedEntry P h i j (some ⟨a,k⟩)

theorem honest_current_branch (h : Bits w) (a : (P h).Path) (k : Fin ((P h).instrument.rank a))
    {r : ℕ} (ρ : JointOperator d r) :
    let s : Workspace P := some ⟨h,a,k⟩
    let L := extendReference d r ((P h).instrument.kraus a k)
    (finishRow P (rows P h)).instrument.branch s ρ = L * ρ * Lᴴ := by
  let s : Workspace P := some ⟨h,a,k⟩
  let F := (finishRow P (rows P h)).instrument
  let f (i : Fin (1*workspaceDim P)) := let L := extendReference d r (F.kraus s i); L * ρ * Lᴴ
  change (∑ i : Fin (1*workspaceDim P), f i) = _
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Fintype.sum_unique,
    ← (workspaceIndex P).sum_comp]
  change (∑ t : Workspace P, f (finProdFinEquiv ((0:Fin 1),workspaceIndex P t))) = _
  rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ s)]
  · change (extendReference d r (F.kraus s _) * ρ * (extendReference d r (F.kraus s _))ᴴ) = _
    exact congrArg (fun K => extendReference d r K * ρ * (extendReference d r K)ᴴ)
      (honest_current_kraus P h a k)
  · intro t _ distinct
    change (extendReference d r (F.kraus s _) * ρ * (extendReference d r (F.kraus s _))ᴴ) = 0
    have zero : F.kraus s (finProdFinEquiv ((0:Fin 1),workspaceIndex P t)) = 0 :=
      (honest_traced_kraus P h s t).trans (ite_eq_right distinct)
    exact (congrArg (fun K => extendReference d r K * ρ * (extendReference d r K)ᴴ) zero).trans (by
      simp [extendReference])

section Native

open V19CHVIdealStrategy V19CHVPrefixExecution V19CHVQueryStrategy V19OperationalPooledCHV V19PublicKey
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] V19Grid.schedule

open private OwfCommit.V19CHVIdealStrategy.targetFor from V19CHVIdealStrategy

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {normal : (V19Grid.schedule I.wire f).normal n = true} {sign : Bool} {accuracy b : ℕ}
  (X : Native I f n normal sign accuracy b)
  (c : Fin ((V19Grid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((V19Grid.schedule I.wire f).repetitionsPred n+1))
  {contexts : ℕ} (context : PMF (Fin contexts))

local notation "N₀" => X.recorder.circuit
local notation "pivots₀" => (V19SourceExtraction.pivots n (d n))
local notation "width₀" => (V19Parameters.output n 0)

/-- Each depth allocates a fresh local workspace. A switching depth uses
that same workspace for both spectral operations. -/
def nativeNode (pick : Pick X) (η : ℝ) (ηpos : 0 < η) (ηupper : η ≤ 1/2)
    (pos w : ℕ) (q : Coord X) : Node (Coord X) (N₀).memory pos w q :=
  let P₀ := V19CHVCoherentRow.rowProgram N₀ ((V19Abort.rule I.wire f).valid n)
    (V19CHVWireOracle.selectedOffset X c j pick) pos w q
  ⟨fun y => finishRow P₀ (rewind P₀ η ηpos ηupper y),finishRow P₀ (switch P₀ η ηpos ηupper)⟩

/-- This version can replace the node family in the existing pre-tail
strategy without changing its stop type or honest tail. -/
def nativeStopped (a : Fin (pivots₀+1)) (η : ℝ) (ηpos : 0 < η) (ηupper : η ≤ 1/2) :
    StoppedQueries X c j context := fun v pick q =>
  OwfCommit.V19CHVSourceInput.reportMap
    (V19CHVIdealStrategy.choose (nativeNode X c j pick η ηpos ηupper) a.val (width₀+(pivots₀-a.val)) 0
      (OwfCommit.V19CHVIdealStrategy.targetFor a (V19CHVPrefixExecution.target (b := b) c j context v)) q)
    (Option.map fun p => ⟨a,p⟩)

end Native

section Comparison

private def signOf (b : Bool) : ℂ := if b then -1 else 1
private def hadamardBias (b : Bool) : Operator 2 := !![0,signOf b / 2;signOf b / 2,0]
private def hadamardRoot (b : Bool) : Operator 2 := !![4/5,signOf b * (3/5);signOf b * (3/5),4/5]

private theorem hadamardRoot_psd (b : Bool) : (hadamardRoot b).PosSemidef := by
  let H : Operator 2 := !![1,signOf b;1,-signOf b]
  let D : Operator 2 := diagonal ![((7/10 : ℝ) : ℂ),((1/10 : ℝ) : ℂ)]
  have pos : D.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    fin_cases i
    · change (0 : ℂ) ≤ ((7/10 : ℝ) : ℂ)
      exact_mod_cast (show (0 : ℝ) ≤ 7/10 by norm_num)
    · change (0 : ℂ) ≤ ((1/10 : ℝ) : ℂ)
      exact_mod_cast (show (0 : ℝ) ≤ 1/10 by norm_num)
  have equal : Hᴴ * D * H = hadamardRoot b := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> cases b <;>
      norm_num [H,D,hadamardRoot,signOf,Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply]
  exact equal ▸ pos.conjTranspose_mul_mul_same H

private theorem hadamardRoot_eq (b : Bool) : CFC.sqrt (1+(2*(24/25 : ℝ)) • hadamardBias b) = hadamardRoot b := by
  have square : hadamardRoot b * hadamardRoot b = 1 + (2*(24/25 : ℝ)) • hadamardBias b := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> cases b <;>
      norm_num [hadamardRoot,hadamardBias,signOf,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,Complex.real_smul]
  rw [← square]
  have gram := Matrix.posSemidef_conjTranspose_mul_self (hadamardRoot b)
  rw [(hadamardRoot_psd b).1] at gram
  exact (CFC.sqrt_eq_iff _ _ gram.nonneg (hadamardRoot_psd b).nonneg).mpr rfl

private theorem half_square : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1/2 : ℝ) := by
  rw [← pow_two,inv_pow,Real.sq_sqrt (by norm_num)]
  norm_num

/-- One binary Hadamard row on a blank qubit gives Record weight `1/5`
for either label. Compressing the bias to the blank before taking the
square root gives zero weight for both. The coin parameter is `1/50`. -/
theorem record_noncommutation (b : Bool) :
    let H : Operator 2 := (Real.sqrt 2)⁻¹ • !![(1:ℂ),1;1,-1]
    let B := Matrix.diagonal (fun i : Fin 2 => if i = (if b then 1 else 0) then (1:ℂ) else 0)
    let D := Hᴴ * B * H - (1/2 : ℝ) • (1 : Operator 2)
    let L := V19CHVIdealStrategy.recordSuccess D (24/25 : ℝ)
    let C := V19CHVIdealStrategy.recordSuccess
      (D.submatrix (fun _ : Fin 1 => (0 : Fin 2)) (fun _ : Fin 1 => (0 : Fin 2))) (24/25 : ℝ)
    (Lᴴ * L) 0 0 = (1/5 : ℂ) ∧ (Cᴴ * C) 0 0 = 0 := by
  dsimp only
  have hBias : (((Real.sqrt 2)⁻¹ • !![(1:ℂ),1;1,-1] : Operator 2)ᴴ *
      Matrix.diagonal (fun i : Fin 2 => if i = (if b then 1 else 0) then (1:ℂ) else 0) *
      ((Real.sqrt 2)⁻¹ • !![(1:ℂ),1;1,-1])) - (1/2 : ℝ) • (1 : Operator 2) = hadamardBias b := by
    rw [Matrix.conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,half_square]
    ext i j : 1
    fin_cases i <;> fin_cases j <;> cases b <;>
      norm_num [hadamardBias,signOf,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,Matrix.conjTranspose_apply,
        Complex.real_smul]
  rw [hBias]
  constructor
  · unfold V19CHVIdealStrategy.recordSuccess
    rw [hadamardRoot_eq,Matrix.conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,smul_smul,half_square,
      Matrix.conjTranspose_sub,Matrix.conjTranspose_one,(hadamardRoot_psd b).1]
    cases b <;> norm_num [hadamardRoot,signOf,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,Complex.real_smul]
  · have zero : (hadamardBias b).submatrix (fun _ : Fin 1 => (0 : Fin 2)) (fun _ : Fin 1 => (0 : Fin 2)) = 0 := by
      ext i j : 1
      fin_cases i
      fin_cases j
      rfl
    simp [zero,V19CHVIdealStrategy.recordSuccess]

end Comparison

end
end OwfCommit.V19CHVFullSpaceNode
