import OwfCommit.Arguments.Graph.HamiltonianProtocol
import OwfCommit.Opening.OpeningMeasurement
import OwfCommit.Commitment.XorHybrid

/-!
# The coherent graph opening test

The full verifier has already accepted the state. The test remembers the
selected public edge and its transcript, projects away dummy edges, and
submits the selected bit and witness. Only the challenge with measurement
dephases that bit. The continuation effect is shared by both challenges.
-/

namespace OwfCommit.EdgeDephasing

open HamiltonianProtocol Matrix
open scoped BigOperators ComplexOrder

variable {d : ℕ}

def selection (p : Fin d → Bool) (ρ : Operator d) : Operator d :=
  fun i j => if p i && p j then ρ i j else 0

def selectionProjector (p : Fin d → Bool) : Operator d :=
  diagonal fun i => if p i then 1 else 0

theorem selection_eq_conjugation (p : Fin d → Bool) (ρ : Operator d) :
    selection p ρ = selectionProjector p * ρ * (selectionProjector p)ᴴ := by
  ext i j : 1
  cases hi : p i <;> cases hj : p j <;>
    simp [selection, selectionProjector, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul,
      Matrix.mul_diagonal, hi, hj]

theorem selection_pos (p : Fin d → Bool) {ρ : Operator d} (hρ : ρ.PosSemidef) :
    (selection p ρ).PosSemidef := by
  rw [selection_eq_conjugation]
  exact hρ.mul_mul_conjTranspose_same _

theorem selection_trace_le (p : Fin d → Bool) {ρ : Operator d} (hρ : ρ.PosSemidef) :
    (selection p ρ).trace.re ≤ ρ.trace.re := by
  simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
  apply Finset.sum_le_sum
  intro i _
  cases hi : p i
  · simpa [selection, hi] using
      (Complex.nonneg_iff.mp (hρ.diag_nonneg (i := i))).1
  · simp [selection, hi]

theorem dephase_eq_sum_selection (bit : Fin d → Bool) (ρ : Operator d) :
    XorHybrid.dephase bit ρ =
      ∑ value : Bool, selection (fun i => bit i == value) ρ := by
  ext i j : 1
  cases hi : bit i <;> cases hj : bit j <;>
    simp [XorHybrid.dephase, Matrix.add_apply, selection, hi, hj]

theorem dephase_pos (bit : Fin d → Bool) {ρ : Operator d} (hρ : ρ.PosSemidef) :
    (XorHybrid.dephase bit ρ).PosSemidef := by
  rw [dephase_eq_sum_selection]
  exact Matrix.posSemidef_sum _ fun _ _ => selection_pos _ hρ

theorem dephase_trace (bit : Fin d → Bool) (ρ : Operator d) :
    (XorHybrid.dephase bit ρ).trace = ρ.trace := by
  simp [Matrix.trace, Matrix.diag, XorHybrid.dephase]

structure Labels (d M : ℕ) where
  present : Fin M → Fin d → Bool
  transcript : Fin M → Fin d → Transcript
  bit : Fin M → Fin d → Bool
  witness : Fin M → Fin d → Message

def Labels.measuredBit {M : ℕ} (L : Labels d M) (edge : Fin M) (basis : Fin d) : Bool :=
  L.present edge basis && L.bit edge basis

/-- A verified full-response state. Classical slot presence and transcripts
have no cross-history coherence. The verifier's other registers can be
coherent and the state need not have unit trace. -/
structure AcceptedData (P : BitProtocol) (n d M : ℕ) where
  labels : Labels d M
  state : Operator d
  statePos : state.PosSemidef
  traceLeOne : state.trace.re ≤ 1
  effect : Operator d
  effectPos : effect.PosSemidef
  effectLeOne : (1 - effect).PosSemidef
  classicalState : ∀ edge i j, labels.transcript edge i ≠ labels.transcript edge j → state i j = 0
  classicalEffect : ∀ edge i j, labels.transcript edge i ≠ labels.transcript edge j → effect i j = 0
  classicalPresence : ∀ edge i j, labels.present edge i ≠ labels.present edge j → state i j = 0
  verified : ∀ edge i j, state i j ≠ 0 → labels.present edge i = true →
    labels.present edge j = true →
    P.verify n (labels.transcript edge i) (labels.bit edge i) (labels.witness edge i) = true ∧
    P.verify n (labels.transcript edge j) (labels.bit edge j) (labels.witness edge j) = true

/-- Basis labels for the full graph response. Graph sizes and the real edge
at a padded slot may vary across classical histories. -/
structure FullBasis (d M : ℕ) where
  vertices : Fin d → ℕ
  graph : (basis : Fin d) → Graph (vertices basis)
  commitments : (basis : Fin d) → Commitments (vertices basis)
  response : (basis : Fin d) → FullResponse (vertices basis)
  slot : (basis : Fin d) → Fin M → Option (Edge (vertices basis))

namespace FullBasis

variable {M : ℕ} (F : FullBasis d M)

def labels : Labels d M where
  present edge i := (F.slot i edge).isSome
  transcript edge i := ((F.slot i edge).map (F.commitments i)).getD []
  bit edge i := ((F.slot i edge).map (relabelGraph (F.response i).π (F.graph i))).getD false
  witness edge i := ((F.slot i edge).map (F.response i).witness).getD []

def accepted (P : BitProtocol) (n : ℕ) (i : Fin d) : Bool :=
  checkFull P n (F.graph i) (F.commitments i) (F.response i)

theorem local_valid (P : BitProtocol) (n : ℕ) (edge : Fin M) (i : Fin d)
    (ha : F.accepted P n i = true) (hp : F.labels.present edge i = true) :
    P.verify n (F.labels.transcript edge i) (F.labels.bit edge i)
      (F.labels.witness edge i) = true := by
  cases hs : F.slot i edge with
  | none => simp [labels, hs] at hp
  | some e =>
    have hall := of_decide_eq_true ha
    simpa [labels, hs] using hall e

end FullBasis

namespace AcceptedData

variable {P : BitProtocol} {n M : ℕ}

/-- Link the opening labels to the actual full response verifier. The
postselection hypothesis keeps the original, unconditioned Born weight. -/
def ofGraph (F : FullBasis d M) (ρ E : Operator d) (hρ : ρ.PosSemidef)
    (htrace : ρ.trace.re ≤ 1) (hE : E.PosSemidef) (hEc : (1-E).PosSemidef)
    (hstate : ∀ edge i j, F.labels.transcript edge i ≠ F.labels.transcript edge j → ρ i j = 0)
    (heffect : ∀ edge i j, F.labels.transcript edge i ≠ F.labels.transcript edge j → E i j = 0)
    (hpresence : ∀ edge i j, F.labels.present edge i ≠ F.labels.present edge j → ρ i j = 0)
    (haccept : ∀ i j, ρ i j ≠ 0 → F.accepted P n i = true ∧ F.accepted P n j = true) :
    AcceptedData P n d M where
  labels := F.labels
  state := ρ
  statePos := hρ
  traceLeOne := htrace
  effect := E
  effectPos := hE
  effectLeOne := hEc
  classicalState := hstate
  classicalEffect := heffect
  classicalPresence := hpresence
  verified edge i j h hp hq :=
    ⟨F.local_valid P n edge i (haccept i j h).1 hp,
      F.local_valid P n edge j (haccept i j h).2 hq⟩

/-- Obtain the accepted state by measuring the public acceptance flag
without normalizing the selected branch. -/
def ofPostselection (F : FullBasis d M) (ρ E : Operator d) (hρ : ρ.PosSemidef)
    (htrace : ρ.trace.re ≤ 1) (hE : E.PosSemidef) (hEc : (1-E).PosSemidef)
    (hstate : ∀ edge i j, F.labels.transcript edge i ≠ F.labels.transcript edge j → ρ i j = 0)
    (heffect : ∀ edge i j, F.labels.transcript edge i ≠ F.labels.transcript edge j → E i j = 0)
    (hpresence : ∀ edge i j, F.labels.present edge i ≠ F.labels.present edge j → ρ i j = 0) :
    AcceptedData P n d M := by
  let p := F.accepted P n
  refine ofGraph F (selection p ρ) E (selection_pos p hρ)
    ((selection_trace_le p hρ).trans htrace) hE hEc ?_ heffect ?_ ?_
  · intro e i j hij
    simp [selection, hstate e i j hij]
  · intro e i j hij
    simp [selection, hpresence e i j hij]
  · intro i j hij
    change p i = true ∧ p j = true
    cases hi : p i <;> cases hj : p j <;> simp_all [selection]

variable (D : AcceptedData P n d M)

def stepLabel (i : ℕ) : Fin d → Bool :=
  if hi : i < M then D.labels.measuredBit ⟨i, hi⟩ else fun _ => false

/-- Measure all preceding padded edge bits, discarding those outcomes. -/
def hybridState : ℕ → Operator d
  | 0 => D.state
  | i + 1 => XorHybrid.dephase (D.stepLabel i) (hybridState i)

theorem hybridState_step (edge : Fin M) :
    D.hybridState (edge.val+1) =
      XorHybrid.dephase (D.labels.measuredBit edge) (D.hybridState edge.val) := by
  change XorHybrid.dephase (D.stepLabel edge.val) (D.hybridState edge.val) = _
  simp [stepLabel, edge.isLt]

theorem hybridState_pos (i : ℕ) : (D.hybridState i).PosSemidef := by
  induction i with
  | zero => exact D.statePos
  | succ i ih => exact dephase_pos _ ih

theorem hybridState_trace (i : ℕ) : (D.hybridState i).trace = D.state.trace := by
  induction i with
  | zero => rfl
  | succ i ih => rw [hybridState, dephase_trace, ih]

theorem hybridState_zero (i : ℕ) (a b : Fin d) (h : D.state a b = 0) :
    D.hybridState i a b = 0 := by
  induction i with
  | zero => exact h
  | succ i ih =>
    change XorHybrid.dephase (D.stepLabel i) (D.hybridState i) a b = 0
    simp [XorHybrid.dephase, ih]

noncomputable def hybrid (i : ℕ) : ℝ := (D.effect * D.hybridState i).trace.re

/-- Submit only a real opening. Dummy branches carry zero mass in the
selected test and contribute zero to the adjacent hybrid difference. -/
def coherent (edge : Fin M) : OpeningTest where
  dim := d
  transcript := D.labels.transcript edge
  bit := D.labels.measuredBit edge
  witness := D.labels.witness edge
  state := selection (D.labels.present edge) (D.hybridState edge.val)
  effect := D.effect
  state_pos := selection_pos _ (D.hybridState_pos _)
  trace_le_one := (selection_trace_le _ (D.hybridState_pos _)).trans (by
    rw [D.hybridState_trace]
    exact D.traceLeOne)
  effect_pos := D.effectPos
  effect_le_one := D.effectLeOne
  classical_state i j hij := by
    simp [selection, D.hybridState_zero edge.val i j (D.classicalState edge i j hij)]
  classical_effect := D.classicalEffect edge

theorem coherent_challengeState (edge : Fin M) (measureBit : Bool) :
    (D.coherent edge).challengeState P n measureBit =
      if measureBit then XorHybrid.dephase (D.labels.measuredBit edge) (D.coherent edge).state
      else (D.coherent edge).state := by
  ext a b : 1
  by_cases hab : D.hybridState edge.val a b = 0
  · cases measureBit <;>
      simp [OpeningTest.challengeState, coherent, selection, XorHybrid.dephase, hab]
  · have hn : D.state a b ≠ 0 := fun h => hab (D.hybridState_zero edge.val a b h)
    cases ha : D.labels.present edge a <;> cases hb : D.labels.present edge b
    · cases measureBit <;>
        simp [OpeningTest.challengeState, coherent, selection, XorHybrid.dephase, ha]
    · cases measureBit <;>
        simp [OpeningTest.challengeState, coherent, selection, XorHybrid.dephase, ha]
    · cases measureBit <;>
        simp [OpeningTest.challengeState, coherent, selection, XorHybrid.dephase, hb]
    · obtain ⟨hvₐ, hvᵦ⟩ := D.verified edge a b hn ha hb
      cases measureBit <;>
        simp [OpeningTest.challengeState, coherent, selection, XorHybrid.dephase,
          Labels.measuredBit, ha, hb, hvₐ, hvᵦ]

theorem coherent_challengeState_pos (edge : Fin M) (measureBit : Bool) :
    ((D.coherent edge).challengeState P n measureBit).PosSemidef := by
  rw [D.coherent_challengeState]
  cases measureBit
  · exact (D.coherent edge).state_pos
  · exact dephase_pos _ (D.coherent edge).state_pos

theorem coherent_challengeState_trace (edge : Fin M) (measureBit : Bool) :
    ((D.coherent edge).challengeState P n measureBit).trace = (D.coherent edge).state.trace := by
  rw [D.coherent_challengeState]
  cases measureBit
  · rfl
  · exact dephase_trace _ _

theorem coherentDelta (edge : Fin M) :
    (D.coherent edge).challengeState P n false - (D.coherent edge).challengeState P n true =
      D.hybridState edge.val - D.hybridState (edge.val + 1) := by
  rw [D.coherent_challengeState, D.coherent_challengeState, D.hybridState_step]
  change selection (D.labels.present edge) (D.hybridState edge.val) -
      XorHybrid.dephase (D.labels.measuredBit edge)
        (selection (D.labels.present edge) (D.hybridState edge.val)) = _
  ext a b : 1
  change selection (D.labels.present edge) (D.hybridState edge.val) a b -
      XorHybrid.dephase (D.labels.measuredBit edge)
        (selection (D.labels.present edge) (D.hybridState edge.val)) a b =
    D.hybridState edge.val a b -
      XorHybrid.dephase (D.labels.measuredBit edge) (D.hybridState edge.val) a b
  by_cases hab : D.hybridState edge.val a b = 0
  · simp [selection, XorHybrid.dephase, hab]
  · have hn : D.state a b ≠ 0 := fun h => hab (D.hybridState_zero edge.val a b h)
    have hp : D.labels.present edge a = D.labels.present edge b := by
      by_contra h
      exact hn (D.classicalPresence edge a b h)
    cases ha : D.labels.present edge a
    · have hb : D.labels.present edge b = false := hp.symm.trans ha
      simp [selection, XorHybrid.dephase, Labels.measuredBit, ha, hb]
    · have hb : D.labels.present edge b = true := hp.symm.trans ha
      simp [selection, XorHybrid.dephase, ha, hb]

/-- The selected coherent opening test realizes exactly the difference of
the two successive physical dephasing hybrids. -/
theorem coherentGap (edge : Fin M) :
    (D.coherent edge).signedGap P n = D.hybrid edge.val - D.hybrid (edge.val + 1) := by
  unfold OpeningTest.signedGap hybrid
  rw [← Complex.sub_re, ← Matrix.trace_sub, ← mul_sub, D.coherentDelta]
  change (D.effect * (D.hybridState edge.val - D.hybridState (edge.val + 1))).trace.re = _
  rw [mul_sub, Matrix.trace_sub, Complex.sub_re]

end AcceptedData

end OwfCommit.EdgeDephasing
