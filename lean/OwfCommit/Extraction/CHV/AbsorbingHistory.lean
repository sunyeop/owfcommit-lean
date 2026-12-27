import OwfCommit.Extraction.CHV.IdealStrategy
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
# Absorbing history at complete CHV row boundaries

The tag on entry records whether the *previous* completed row was live. Fine
instruments that preserve that tag yield Record and Rewind operators that
preserve it as well, including the spectral corrections. The next tag may
refine the old tag after the whole instrument, when a new report is available.
-/

namespace OwfCommit.CHVAbsorbingHistory

open Matrix ClassicalInteraction HeavyParentInstrument
open scoped Classical ComplexOrder MatrixOrder Kronecker
noncomputable section

section Sectors

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

def projector (live : α → Bool) : Matrix α α ℂ :=
  diagonal fun i => if live i then 1 else 0

omit [Fintype α] in
@[simp] theorem projector_adjoint (live : α → Bool) :
    (projector live)ᴴ = projector live := by
  rw [projector, Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  cases h : live i <;> simp [h]

@[simp] theorem projector_sq (live : α → Bool) :
    projector live * projector live = projector live := by
  rw [projector, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  cases live i <;> simp

/-- A block matrix cannot change the already committed history tag. -/
def Sectorwise (live : α → Bool) (K : Matrix α α ℂ) : Prop :=
  ∀ i j, live i ≠ live j → K i j = 0

theorem sectorwise_iff_commute (live : α → Bool) (K : Matrix α α ℂ) :
    Sectorwise live K ↔ Commute K (projector live) := by
  constructor
  · intro h
    apply Matrix.ext
    intro i j
    simp only [projector, Matrix.mul_diagonal, Matrix.diagonal_mul]
    cases hi : live i <;> cases hj : live j <;> simp_all [h i j]
  · intro h i j hd
    have he := congrArg (fun M : Matrix α α ℂ => M i j) h.eq
    simp only [projector, Matrix.mul_diagonal, Matrix.diagonal_mul] at he
    cases hi : live i <;> cases hj : live j <;> simp_all

/-- A coherently controlled evolution acting blockwise on full history
labels preserves any older liveness predicate on those labels. -/
theorem blockDiagonal_sectorwise {I : Type} [DecidableEq I] {X : I → Type}
    (live : I → Bool) (K : ∀ i, Matrix (X i) (X i) ℂ) :
    Sectorwise (fun p : Σ i, X i => live p.1) (blockDiagonal' K) := by
  intro i j h
  exact Matrix.blockDiagonal'_apply_ne K i.2 j.2 (fun he => h (congrArg live he))

namespace Sectorwise

variable {live : α → Bool} {K L : Matrix α α ℂ}

omit [Fintype α] in
theorem zero : Sectorwise live (0 : Matrix α α ℂ) := fun _ _ _ => rfl

omit [Fintype α] in
theorem one [DecidableEq α] : Sectorwise live (1 : Matrix α α ℂ) := by
  intro i j h
  exact Matrix.one_apply_ne (fun e => h (congrArg live e))

omit [Fintype α] in
theorem add (hK : Sectorwise live K) (hL : Sectorwise live L) : Sectorwise live (K+L) := by
  intro i j h
  simp [hK i j h, hL i j h]

omit [Fintype α] in
theorem sub (hK : Sectorwise live K) (hL : Sectorwise live L) : Sectorwise live (K-L) := by
  intro i j h
  simp [hK i j h, hL i j h]

omit [Fintype α] in
theorem smul (r : ℝ) (hK : Sectorwise live K) : Sectorwise live (r • K) := by
  intro i j h
  simp [hK i j h]

omit [Fintype α] in
theorem adjoint (hK : Sectorwise live K) : Sectorwise live Kᴴ := by
  intro i j h
  simp [Matrix.conjTranspose_apply, hK j i h.symm]

theorem mul (hK : Sectorwise live K) (hL : Sectorwise live L) : Sectorwise live (K*L) :=
  (sectorwise_iff_commute live _).mpr
    (((sectorwise_iff_commute live _).mp hK).mul_left ((sectorwise_iff_commute live _).mp hL))

omit [Fintype α] in
theorem sum {ι : Type*} (s : Finset ι) {ks : ι → Matrix α α ℂ}
    (h : ∀ i ∈ s, Sectorwise live (ks i)) : Sectorwise live (∑ i ∈ s, ks i) := by
  intro i j hn
  rw [Matrix.sum_apply]
  exact Finset.sum_eq_zero fun a ha => h a ha i j hn

theorem sqrt (hK : Sectorwise live K) : Sectorwise live (CFC.sqrt K) :=
  (sectorwise_iff_commute live _).mpr
    (((sectorwise_iff_commute live _).mp hK).cfcₙ_nnreal NNReal.sqrt)

theorem inv [DecidableEq α] (hK : Sectorwise live K) : Sectorwise live K⁻¹ := by
  apply (sectorwise_iff_commute live _).mpr
  have hh := ((sectorwise_iff_commute live _).mp hK).eq
  by_cases h : IsUnit K.det
  · change K⁻¹ * projector live = projector live * K⁻¹
    calc
      _ = K⁻¹ * (projector live * K) * K⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h, Matrix.mul_one]
      _ = _ := by
        rw [← hh, ← Matrix.mul_assoc K⁻¹ K, Matrix.nonsing_inv_mul _ h, Matrix.one_mul]
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ h]
    exact Commute.zero_left _

end Sectorwise

/-- At a completed row, new malformed outputs can turn live into dead.
This condition says a previously dead input can never become live. -/
def NoRevival (before : α → Bool) (after : β → Bool) (K : Matrix β α ℂ) : Prop :=
  ∀ i j, after i = true → before j = false → K i j = 0

omit [Fintype α] in
theorem Sectorwise.noRevival {live next : α → Bool} {K : Matrix α α ℂ}
    (hk : Sectorwise live K) (refineLive : ∀ i, next i = true → live i = true) :
    NoRevival live next K := by
  intro i j hi hj
  exact hk i j (by simp [refineLive i hi, hj])

omit [Fintype α] [Fintype γ] in
theorem NoRevival.mul {a : α → Bool} {b : β → Bool} {c : γ → Bool}
    {K : Matrix β α ℂ} {L : Matrix γ β ℂ}
    (hL : NoRevival b c L) (hK : NoRevival a b K) : NoRevival a c (L*K) := by
  intro i j hi hj
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro p _
  cases hp : b p
  · simp [hL i p hi hp]
  · simp [hK p j hp hj]

theorem NoRevival.projector_mul {before : α → Bool} {after : β → Bool}
    {K : Matrix β α ℂ} (h : NoRevival before after K) :
    projector after * K * projector before = projector after * K := by
  ext i j : 1
  simp only [projector, Matrix.mul_diagonal, Matrix.diagonal_mul]
  cases hi : after i <;> cases hj : before j <;> simp_all [h i j]

/-- Keep the original Born mass on the live sector. -/
def livePart (live : α → Bool) (ρ : Matrix α α ℂ) : Matrix α α ℂ :=
  projector live * ρ * projector live

/-- Live postselection at a completed row only depends on the previously
live input block. This also discards any live/dead coherence across the old
boundary. -/
theorem NoRevival.livePart_conjugate {before : α → Bool} {after : β → Bool}
    {K : Matrix β α ℂ} (h : NoRevival before after K) (ρ : Matrix α α ℂ) :
    livePart after (K * ρ * Kᴴ) = livePart after (K * livePart before ρ * Kᴴ) := by
  have he := h.projector_mul
  have hs := congrArg Matrix.conjTranspose he
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    projector_adjoint, projector_adjoint] at hs
  unfold livePart
  calc
    _ = (projector after * K) * ρ * (Kᴴ * projector after) := by
      simp only [Matrix.mul_assoc]
    _ = (projector after * K * projector before) * ρ *
          (projector before * (Kᴴ * projector after)) := by rw [he, hs]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem NoRevival.livePart_sum {ι : Type*} (s : Finset ι)
    {before : α → Bool} {after : β → Bool} {K : ι → Matrix β α ℂ}
    (h : ∀ i ∈ s, NoRevival before after (K i)) (ρ : Matrix α α ℂ) :
    livePart after (∑ i ∈ s, K i * ρ * (K i)ᴴ) =
      livePart after (∑ i ∈ s, K i * livePart before ρ * (K i)ᴴ) := by
  simp only [livePart, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun i hi => (h i hi).livePart_conjugate ρ

omit [Fintype α] [Fintype β] in
/-- The tag concerns the history only, so appending an untouched reference
preserves the no-revival condition. -/
theorem NoRevival.reference {r : ℕ} {before : α → Bool} {after : β → Bool}
    {K : Matrix β α ℂ} (h : NoRevival before after K) :
    NoRevival (fun p : α × Fin r => before p.1) (fun p : β × Fin r => after p.1)
      (K ⊗ₖ (1 : Operator r)) := by
  intro i j hi hj
  simp [h i.1 j.1 hi hj]

/-- Any terminal effect supported on live reports has the same score after
dropping the other blocks, without a normalization or probability loss. -/
theorem trace_livePart {live : α → Bool} {E : Matrix α α ℂ}
    (hE : livePart live E = E) (ρ : Matrix α α ℂ) :
    (E * livePart live ρ).trace = (E * ρ).trace := by
  calc
    _ = ((E * projector live * ρ) * projector live).trace := by
      simp only [livePart, Matrix.mul_assoc]
    _ = ((projector live * E * projector live) * ρ).trace := by
      rw [Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [← livePart, hE]

theorem NoRevival.terminal_score {before : α → Bool} {after : β → Bool}
    {K : Matrix β α ℂ} (h : NoRevival before after K) {E : Matrix β β ℂ}
    (hE : livePart after E = E) (ρ : Matrix α α ℂ) :
    (E * (K * ρ * Kᴴ)).trace = (E * (K * livePart before ρ * Kᴴ)).trace := by
  rw [← trace_livePart hE (K * ρ * Kᴴ), h.livePart_conjugate, trace_livePart hE]

/-- A completed round can retain a stricter live set. Its output selection
is unchanged if the older dead sector has already been dropped. -/
theorem livePart_refine {live next : α → Bool}
    (refineLive : ∀ i, next i = true → live i = true) (ρ : Matrix α α ℂ) :
    livePart next (livePart live ρ) = livePart next ρ := by
  have h : projector next * projector live = projector next := by
    rw [projector, projector, diagonal_mul_diagonal]
    congr 1
    funext i
    cases he : next i
    · simp
    · simp [refineLive i he]
  have hs := congrArg Matrix.conjTranspose h
  simp only [Matrix.conjTranspose_mul, projector_adjoint] at hs
  unfold livePart
  calc
    _ = (projector next * projector live) * ρ * (projector live * projector next) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, hs]

end Sectors

/-- An original instrument with a fixed control sector restricts to the
previously live input block, even with an untouched reference. -/
theorem branch_livePart {d r : ℕ} {Ω : Type} [Fintype Ω] {live : Fin d → Bool}
    (I : Instrument Ω d) (h : ∀ z i, Sectorwise live (I.kraus z i)) (z : Ω)
    (ρ : JointOperator d r) :
    livePart (fun p => live p.1) (I.branch z ρ) =
      livePart (fun p => live p.1) (I.branch z (livePart (fun p => live p.1) ρ)) :=
  NoRevival.livePart_sum Finset.univ
    (fun i _ => ((h z i).noRevival (fun _ => id)).reference) ρ

section Programs

variable {d : ℕ} {X Y : Type} {live : Fin d → Bool}

/-- Future branches only use the live part of the input in their own live
output block. This is a statement about the entire quantum branch. -/
def LiveLaw (live : Fin d → Bool) (P : Program X d) : Prop :=
  ∀ (z : P.Path) {r : ℕ} (ρ : JointOperator d r),
    livePart (fun p => live p.1) (P.instrument.branch z ρ) =
      livePart (fun p => live p.1) (P.instrument.branch z (livePart (fun p => live p.1) ρ))

theorem LiveLaw.of_sectorwise {P : Program X d}
    (h : ∀ z i, Sectorwise live (P.instrument.kraus z i)) : LiveLaw live P :=
  fun z _ ρ => branch_livePart P.instrument h z ρ

theorem LiveLaw.continueWith {P : Program X d} {next : X → Program Y d}
    (hp : LiveLaw live P) (hn : ∀ x, LiveLaw live (next x)) :
    LiveLaw live (P.continueWith next) := by
  rintro ⟨z,w⟩ r ρ
  change livePart _ ((keepDependent P.instrument (fun z => (next (P.report z)).instrument)).branch
    ⟨z,w⟩ ρ) = livePart _ ((keepDependent P.instrument
      (fun z => (next (P.report z)).instrument)).branch ⟨z,w⟩ (livePart _ ρ))
  rw [keepDependent_branch, keepDependent_branch, (hn (P.report z)) w (P.instrument.branch z ρ),
    hp z ρ, ← (hn (P.report z)) w]

theorem LiveLaw.draw [Fintype X] (μ : PMF X) : LiveLaw live (Program.draw μ d) := by
  intro z r ρ
  change X at z
  change livePart _ ((InstrumentComposition.sample μ d).branch z ρ) =
    livePart _ ((InstrumentComposition.sample μ d).branch z (livePart _ ρ))
  rw [InstrumentComposition.sample_branch, InstrumentComposition.sample_branch]
  simp only [livePart, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, projector_sq]
  rw [Matrix.mul_assoc (_ * ρ), projector_sq]

theorem LiveLaw.pure (x : X) : LiveLaw live (Program.pure x d) := by
  intro z r ρ
  exact LiveLaw.draw (live := live) (d := d) (PMF.pure ()) z ρ

open private OwfCommit.CHVSourceInput.reportMap from OwfCommit.Extraction.CHV.SourceInput

theorem LiveLaw.reportMap {P : Program X d} (h : LiveLaw live P) (f : X → Y) :
    LiveLaw live (OwfCommit.CHVSourceInput.reportMap P f) := h

/-- A terminal test may depend on the full path, including the decision to
give zero effect to an absent or malformed report. -/
theorem LiveLaw.terminalScore {P : Program X d} (h : LiveLaw live P) {r : ℕ}
    (E : P.Path → JointOperator d r) (ρ : JointOperator d r)
    (supported : ∀ z, livePart (fun p => live p.1) (E z) = E z) :
    (∑ z, (E z * P.instrument.branch z ρ).trace) =
      ∑ z, (E z * P.instrument.branch z (livePart (fun p => live p.1) ρ)).trace := by
  apply Finset.sum_congr rfl
  intro z _
  rw [← trace_livePart (supported z) (P.instrument.branch z ρ), h z ρ, trace_livePart (supported z)]

end Programs

section CHV

open CHVIdealStrategy
variable {w d : ℕ} {Q : Type} {live : Fin d → Bool}

section Rows

variable
    (P : Bits w → Program (Option (Bool × Q)) d)
    (rows : ∀ h z i, Sectorwise live ((P h).instrument.kraus z i))

include rows

theorem effect_sectorwise (h : Bits w) (b : Bool) : Sectorwise live (effect P h b) := by
  change Sectorwise live (∑ p : (P h).Path, if bit P h p = b then
    ∑ i, ((P h).instrument.kraus p i)ᴴ * (P h).instrument.kraus p i else 0)
  apply Sectorwise.sum
  intro p _
  split
  · exact Sectorwise.sum _ fun i _ => (rows h p i).adjoint.mul (rows h p i)
  · exact Sectorwise.zero

theorem mean_sectorwise (y : Bits (w+1)) : Sectorwise live (meanEffect P y) :=
  Sectorwise.smul _ (Sectorwise.sum _ fun h _ => effect_sectorwise P rows h _)

theorem bias_sectorwise (y : Bits (w+1)) : Sectorwise live (bias P y) :=
  (mean_sectorwise P rows y).sub (Sectorwise.one.smul _)

theorem gram_sectorwise (η : ℝ) (y : Bits (w+1)) : Sectorwise live (coinGram P η y) :=
  (Sectorwise.one.smul _).add ((mean_sectorwise P rows y).smul _)

open private OwfCommit.CHVIdealStrategy.stepKraus from OwfCommit.Extraction.CHV.IdealStrategy

/-- Every Kraus path, including the rejected mixture coin, acts inside
the previous history sector. -/
theorem rewind_sectorwise (η : ℝ) (hη : 0 < η) (hη' : η ≤ 1/2) (y : Bits (w+1)) :
    ∀ p i, Sectorwise live ((rewindInstrument P η hη hη' y).kraus p i) := by
  intro p i
  change Sectorwise live (OwfCommit.CHVIdealStrategy.stepKraus P η y p i *
    (CFC.sqrt (coinGram P η y))⁻¹)
  refine Sectorwise.mul ?_ (@Sectorwise.inv (Fin d) _ live _ (instDecidableEqFin d)
    (gram_sectorwise P rows η y).sqrt)
  unfold OwfCommit.CHVIdealStrategy.stepKraus
  split
  · exact (rows p.1 p.2.2 i).smul _
  · exact Sectorwise.zero

end Rows

theorem recordSuccess_sectorwise {D : Operator d} (hD : Sectorwise live D) (a : ℝ) :
    Sectorwise live (recordSuccess D a) := by
  unfold recordSuccess
  exact (Sectorwise.one.sub ((Sectorwise.one.add (hD.smul _)).sqrt)).smul _

theorem record_sectorwise {Y : Type} [Fintype Y] (D : Y → Operator d)
    (h : ∀ y, Sectorwise live (D y)) (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (pos : ∀ y, (1+(2*a) • D y).PosSemidef)
    (norm : ∑ y, D y * D y ≤ (1/2:ℝ) • (1:Operator d)) :
    ∀ z i, Sectorwise live ((recordInstrument D a ha ha' pos norm).kraus z i) := by
  intro z i
  cases z
  · change Sectorwise live (CFC.sqrt (1 - ∑ y, (recordSuccess (D y) a)ᴴ * recordSuccess (D y) a))
    exact (Sectorwise.one.sub (Sectorwise.sum Finset.univ fun y _ =>
      (recordSuccess_sectorwise (h y) a).adjoint.mul (recordSuccess_sectorwise (h y) a))).sqrt
  · exact recordSuccess_sectorwise (h _) a

section Pair

variable (P : Bits w → Program (Option (Bool × Q)) d)
    (rows : ∀ h z i, Sectorwise live ((P h).instrument.kraus z i))
    (η : ℝ) (hη : 0 < η) (hη' : η ≤ 1/2)

include rows

theorem rewind_program_sectorwise (y : Bits (w+1)) :
    ∀ p i, Sectorwise live ((rewind P η hη hη' y).instrument.kraus p i) :=
  rewind_sectorwise P rows η hη hη' y

theorem record_program_sectorwise :
    ∀ p i, Sectorwise live ((record P η hη hη').instrument.kraus p i) :=
  record_sectorwise (bias P) (bias_sectorwise P rows) (1-2*η) (by linarith) (by linarith)
    (fun y => by
      rw [← doubledGram P η y]
      exact (coinGram_posDef P η hη hη' y).posSemidef.smul (by norm_num : (0:ℝ) ≤ 2))
    (bias_parseval_le P)

open private OwfCommit.CHVIdealStrategy.nextAfterRecord from OwfCommit.Extraction.CHV.IdealStrategy

/-- All completed Record–Rewind outcomes obey the live history law,
including the residual Record outcome that halts before a Rewind. -/
theorem recordThenRewind_liveLaw : LiveLaw live (recordThenRewind P η hη hη') := by
  unfold recordThenRewind
  apply LiveLaw.continueWith (LiveLaw.of_sectorwise (record_program_sectorwise P rows η hη hη'))
  intro o
  cases o with
  | none => exact LiveLaw.pure none
  | some y =>
    exact (LiveLaw.of_sectorwise (rewind_program_sectorwise P rows η hη hη' y)).reportMap _

/-- Restrict a complete record–rewind branch to committed live history.
The raw report and both unnormalized updates are those of the original
strategy. Every square root above uses the full row instrument. -/
theorem recordThenRewind_livePart (z : Bits (w+1))
    (q : (rewind P η hη hη' z).Path) {r : ℕ} (ρ : JointOperator d r) :
    livePart (fun p => live p.1) ((recordThenRewind P η hη hη').instrument.branch ⟨some z,q⟩ ρ) =
      livePart (fun p => live p.1) ((recordThenRewind P η hη hη').instrument.branch ⟨some z,q⟩
        (livePart (fun p => live p.1) ρ)) := by
  let T (a : Fin d × Fin r) := live a.1
  let C := record P η hη hη'
  let W := rewind P η hη hη' z
  rw [recordThenRewind_branch, recordThenRewind_branch]
  change livePart T (W.instrument.branch q (C.instrument.branch (some z) ρ)) =
    livePart T (W.instrument.branch q (C.instrument.branch (some z) (livePart T ρ)))
  let past := branch_livePart (r := r) W.instrument (rewind_program_sectorwise P rows η hη hη' z) q
  rw [past (C.instrument.branch (some z) ρ), past (C.instrument.branch (some z) (livePart T ρ))]
  rw [branch_livePart C.instrument (record_program_sectorwise P rows η hη hη') (some z) ρ]

/-- Score the completed pair with a terminal effect that rejects any
history already marked dead at the old boundary. This holds for every
unnormalized branch and every untouched reference. -/
theorem recordThenRewind_terminal_score (z : Bits (w+1))
    (q : (rewind P η hη hη' z).Path) {r : ℕ} (ρ E : JointOperator d r)
    (supported : livePart (fun p => live p.1) E = E) :
    (E * (recordThenRewind P η hη hη').instrument.branch ⟨some z,q⟩ ρ).trace =
      (E * (recordThenRewind P η hη hη').instrument.branch ⟨some z,q⟩
        (livePart (fun p => live p.1) ρ)).trace := by
  exact (trace_livePart supported _).symm.trans
    ((congrArg (fun D : JointOperator d r => (E * D).trace)
      (recordThenRewind_livePart P rows η hη hη' z q ρ)).trans (trace_livePart supported _))

end Pair

end CHV

section Schedule

open CHVIdealStrategy

variable {Q : Type} {d : ℕ} {live : Fin d → Bool}
    (nodes : ∀ pos w q, Node Q d pos w q)
    (rewindLive : ∀ pos w q y, LiveLaw live ((nodes pos w q).rewind y))
    (switchLive : ∀ pos w q, LiveLaw live ((nodes pos w q).recordThenRewind))

open private OwfCommit.CHVIdealStrategy.prepend from OwfCommit.Extraction.CHV.IdealStrategy

include rewindLive in
theorem normal_liveLaw (r k pos : ℕ) (y : Bits (k+r)) (q : Q) :
    LiveLaw live (normal nodes r k pos y q) := by
  induction r generalizing pos q with
  | zero => exact LiveLaw.pure _
  | succ r ih =>
    unfold normal
    apply LiveLaw.continueWith (rewindLive pos _ q y)
    rintro (_ | ⟨row,b,next⟩)
    · exact LiveLaw.pure _
    · exact (ih _ (Fin.tail y) next).reportMap _

include rewindLive switchLive in
theorem switchAt_liveLaw (r k pos : ℕ) (j : Fin r) (y : Bits (k+r)) (q : Q) :
    LiveLaw live (switchAt nodes r k pos j y q) := by
  induction r generalizing pos q with
  | zero => exact j.elim0
  | succ r ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [switchAt, Fin.cases_zero]
      apply LiveLaw.continueWith (switchLive pos _ q)
      rintro (_ | ⟨row,b,next,z⟩)
      · exact LiveLaw.pure _
      · exact (normal_liveLaw nodes rewindLive r k _ (Fin.tail z) next).reportMap _
    · rw [switchAt, Fin.cases_succ]
      apply LiveLaw.continueWith (rewindLive pos _ q y)
      rintro (_ | ⟨row,b,next⟩)
      · exact LiveLaw.pure _
      · exact (ih _ i (Fin.tail y) next).reportMap _

include rewindLive switchLive in
/-- The complete scheduled CHV strategy preserves the live law through
every native query and through the one switching round it may contain. -/
theorem choose_liveLaw (r k pos : ℕ) (y : Bits (k+r)) (q : Q) :
    LiveLaw live (choose nodes r k pos y q) := by
  unfold choose
  apply LiveLaw.continueWith (LiveLaw.draw _)
  intro s
  refine Fin.cases ?_ (fun i => ?_) s
  · rw [branch_zero]
    exact normal_liveLaw nodes rewindLive r k pos y q
  · rw [branch_succ]
    exact switchAt_liveLaw nodes rewindLive switchLive r k pos i y q

/-- Install the ideal Record and Rewind construction on every original
native row instrument, then apply the law to the entire selected strategy. -/
theorem choose_from_rows_liveLaw
    (row : ∀ (_pos w : ℕ) (_q : Q), Bits w → Program (Option (Bool × Q)) d)
    (sectorwise : ∀ pos w q a z i, Sectorwise live ((row pos w q a).instrument.kraus z i))
    (η : ℝ) (hη : 0 < η) (hη' : η ≤ 1/2) (r k pos : ℕ) (y : Bits (k+r)) (q : Q) :
    LiveLaw live (choose (fun pos w q =>
      ⟨rewind (row pos w q) η hη hη', recordThenRewind (row pos w q) η hη hη'⟩)
      r k pos y q) :=
  choose_liveLaw _
    (fun pos w q z => LiveLaw.of_sectorwise
      (rewind_program_sectorwise (row pos w q) (sectorwise pos w q) η hη hη' z))
    (fun pos w q => recordThenRewind_liveLaw (row pos w q) (sectorwise pos w q) η hη hη') r k pos y q

end Schedule

open scoped Matrix in
/-- Projection onto a freshly marked sector before a reversal can destroy
a path that the completed pair would restore. -/
theorem prematureProjection_changes_score :
    let S : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    let E : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
    (E * ((S*S) * E * (S*S)ᴴ)).trace ≠
      (E * ((S*E*S) * E * (S*E*S)ᴴ)).trace := by
  norm_num [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.vecMul, dotProduct, Fin.sum_univ_two]

end
end OwfCommit.CHVAbsorbingHistory
