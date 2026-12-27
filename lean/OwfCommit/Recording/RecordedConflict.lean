import OwfCommit.Arguments.Soundness.NativeWireSoundness
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Matrix.Order

/-!
# Conflicting edge openings after measuring the graph

An edge conflict contributes to the probability of a transition from a valid opening of zero
to a valid opening of one. Grouping pure components by public history lets the test act on
the conditional mixed state with the same scores in both experiments.
-/
namespace OwfCommit.RecordedConflict

open HamiltonianProtocol GraphSoundness Matrix WithLp
open scoped ENNReal InnerProductSpace

noncomputable section

def born {d : ℕ} (v : Fin d → ℂ) (j : Fin d) : ℝ := ‖v j‖ ^ 2

private theorem sum_born {d : ℕ} (v : Fin d → ℂ) :
    ∑ j, born v j = ‖(toLp 2 v : OpeningSpace d)‖ ^ 2 :=
  (EuclideanSpace.norm_sq_eq _).symm

def outer {d : ℕ} (v : Fin d → ℂ) : Operator d := vecMulVec v (star v)

private theorem conjugate_outer {d : ℕ} (U : Operator d) (v : Fin d → ℂ) :
    U * outer v * Uᴴ = outer (U *ᵥ v) := by
  rw [outer, outer, mul_vecMulVec, vecMulVec_mul, ← star_mulVec]

private theorem trace_selected_outer {d : ℕ} (p : Fin d → Bool) (v : Fin d → ℂ) :
    ((EdgeDephasing.selectionProjector p) * outer v).trace.re =
      ∑ j, if p j then born v j else 0 := by
  simp only [trace, diag, Complex.re_sum, EdgeDephasing.selectionProjector, diagonal_mul,
    outer, vecMulVec_apply, Pi.star_apply]
  apply Finset.sum_congr rfl
  intro j _
  have h : ((v j * star (v j)).re) = born v j := by
    change ((v j * (starRingEnd ℂ) (v j)).re) = born v j
    rw [born, Complex.sq_norm, mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  cases p j
  · simp only [Bool.false_eq_true, ite_false, zero_mul, Complex.zero_re]
  · simpa only [ite_true, one_mul] using h

private theorem sum_born_unitary {d : ℕ} (U : unitaryGroup (Fin d) ℂ) (v : Fin d → ℂ) :
    ∑ j, born ((U : Operator d) *ᵥ v) j = ∑ j, born v j := by
  have ht (w : Fin d → ℂ) : (outer w).trace.re = ∑ j, born w j := by
    simpa only [ite_true, EdgeDephasing.selectionProjector, diagonal_one, one_mul] using
      trace_selected_outer (fun _ => true) w
  have hu : (U : Operator d)ᴴ * (U : Operator d) = 1 := Unitary.coe_star_mul_self U
  rw [← ht, ← ht, ← conjugate_outer, trace_mul_cycle, hu, one_mul]

private def reindexUnitary {d : ℕ} (U : unitaryGroup (Fin d) ℂ)
    (target source : Equiv.Perm (Fin d)) : unitaryGroup (Fin d) ℂ := by
  refine ⟨(U : Operator d).submatrix target source, mem_unitaryGroup_iff.mpr ?_⟩
  change (U : Operator d).submatrix target source *
    ((U : Operator d).submatrix target source)ᴴ = 1
  have hu : (U : Operator d) * (U : Operator d)ᴴ = 1 := Unitary.coe_mul_star_self U
  rw [conjTranspose_submatrix, submatrix_mul_equiv, hu, submatrix_one_equiv]

private theorem reindex_evolved {d : ℕ} (U : unitaryGroup (Fin d) ℂ)
    (target source : Equiv.Perm (Fin d)) (v : Fin d → ℂ) (j : Fin d) :
    ((reindexUnitary U target source : Operator d) *ᵥ (v ∘ source)) (target.symm j) =
      ((U : Operator d) *ᵥ v) j := by
  change ((U : Operator d).submatrix target source *ᵥ (v ∘ source)) (target.symm j) = _
  rw [submatrix_mulVec_equiv]
  simp [Function.comp_def]

private def opposite {P n} (C : ControlledOpening.Circuit P n) (j : Fin C.dim) : Bool :=
  P.verify n C.transcript (C.bit j) (C.witness j) && (C.bit j == !C.origin)

private theorem transition_coordinates {P n} (C : ControlledOpening.Circuit P n) :
    C.edgeControl.transition =
      ∑ j, if opposite C j then born ((C.U : Operator C.dim) *ᵥ C.ψ) j else 0 := by
  let y := (C.U : Operator C.dim) *ᵥ C.ψ
  let clip : Fin C.dim → ℂ := fun j => if opposite C j then y j else 0
  let Q : Submodule ℂ (OpeningSpace C.dim) := C.edgeControl.opposite
  have hproj : Q.starProjection (toLp 2 y) = toLp 2 clip := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · intro j hj
      change opposite C j = false at hj
      simp [clip, hj]
    · intro v hv
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      apply Finset.sum_eq_zero
      intro j _
      change v j * star (y j - clip j) = 0
      cases hj : opposite C j
      · have hz : v j = 0 := hv j hj
        simp [hz]
      · simp [clip, hj]
  change ‖Q.starProjection (toLp 2 y)‖ ^ 2 = _
  rw [hproj, ← sum_born]
  apply Finset.sum_congr rfl
  intro j _
  cases hj : opposite C j <;> simp [born, clip, hj, y]

/-- One fully recorded adjacency history, retaining a verified representative
of the full response. The state can still be coherent in the permutation and
opening witnesses. The cycle response is decoded in the continuation basis. -/
structure History (P : BitProtocol) (n d M : ℕ) where
  vertices : ℕ
  graph : Graph vertices
  falseGraph : ¬ Hamiltonian graph
  transcripts : Commitments vertices
  full : FullResponse vertices
  fullVerified : checkFull P n graph transcripts full = true
  slot : Edge vertices ↪ Fin M
  cycle : Fin d → CycleResponse vertices
  state : Fin d → ℂ
  subnormalized : ‖(toLp 2 state : OpeningSpace d)‖ ^ 2 ≤ 1

private def rejectedCycle (h : ℕ) : CycleResponse h where
  cycle := ∅
  witness e := (Finset.notMem_empty e.val e.property).elim

private theorem rejectedCycle_rejected {h} (P : BitProtocol) (n : ℕ) (t : Commitments h) :
    checkCycle P n t (rejectedCycle h) = false := by
  have hn : ¬ IsCycle (∅ : Cycle h) := by
    intro hc
    let u : Fin h := ⟨0, lt_of_lt_of_le (by decide : 0 < 3) hc.1⟩
    have hu : neighbors (∅ : Cycle h) u = ∅ := by
      ext v
      simp only [neighbors, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty]
      unfold adjacent
      split <;> simp
    have hdeg := hc.2.1 u
    rw [hu] at hdeg
    simp at hdeg
  simp [checkCycle, rejectedCycle, validCycle, hn]

/-- Decode the measured cycle response. A malformed or full-response word
uses an empty cycle, which the cycle verifier always rejects. -/
def cycleFromWire (h : ℕ) (word : Message) : CycleResponse h :=
  match GraphWire.decode h word with
  | some (.cycle answer) => answer
  | _ => rejectedCycle h

theorem cycleFromWire_check {h} (P : BitProtocol) (n : ℕ) (G : Graph h)
    (t : Commitments h) (word : Message) :
    checkCycle P n t (cycleFromWire h word) = GraphWire.checkWire P n G t true word := by
  cases hd : GraphWire.decode h word with
  | none => simp [cycleFromWire, GraphWire.checkWire, hd, check, rejectedCycle_rejected]
  | some answer =>
    cases answer <;>
      simp [cycleFromWire, GraphWire.checkWire, hd, check, rejectedCycle_rejected]

namespace History

variable {P n d M} (B : History P n d M)

/-- Construct a recorded history from the measured cycle response words. -/
def ofWire (P : BitProtocol) (n : ℕ) {d M h : ℕ} (graph : Graph h)
    (falseGraph : ¬ Hamiltonian graph) (transcripts : Commitments h) (full : FullResponse h)
    (fullVerified : checkFull P n graph transcripts full = true) (slot : Edge h ↪ Fin M)
    (word : Fin d → Message) (state : Fin d → ℂ)
    (subnormalized : ‖(toLp 2 state : OpeningSpace d)‖ ^ 2 ≤ 1) : History P n d M where
  vertices := h
  graph := graph
  falseGraph := falseGraph
  transcripts := transcripts
  full := full
  fullVerified := fullVerified
  slot := slot
  cycle j := cycleFromWire h (word j)
  state := state
  subnormalized := subnormalized

def record (j : Fin d) : MeasuredRecord M where
  vertices := B.vertices
  graph := B.graph
  falseGraph := B.falseGraph
  transcripts := B.transcripts
  full := B.full
  cycle := B.cycle j
  slot := B.slot

def accept (j : Fin d) : Bool :=
  checkCycle P n B.transcripts (B.cycle j)

theorem jointAccept (j : Fin d) : (B.record j).jointAccept P n = B.accept j := by
  simp [MeasuredRecord.jointAccept, record, accept, B.fullVerified]

def zeroSlot (i : Fin M) : Prop :=
  ∃ e, B.slot e = i ∧ relabelGraph B.full.π B.graph e = false

theorem zeroSlot_of_conflict (i : Fin M) (j : Fin d)
    (h : (B.record j).edgeConflict P n i = true) : B.zeroSlot i := by
  obtain ⟨e, hslot, hbit, _, _⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  exact ⟨e.val, hslot, hbit⟩

end History

/-- The input permutation extracts the full opening registers. The output
permutation swaps in the opening from the decoded cycle response. The
remaining padded workspace is retained in both permutations. -/
structure Routing {P n d M} (B : History P n d M) (e : Edge B.vertices) where
  input : Equiv.Perm (Fin d)
  output : Equiv.Perm (Fin d)
  bit : Fin d → Bool
  witness : Fin d → Message
  source : ∀ j, B.state (input j) ≠ 0 →
    bit j = false ∧ P.verify n (B.transcripts e) false (witness j) = true
  target : ∀ j (he : e ∈ (B.cycle j).cycle),
    bit (output.symm j) = true ∧ witness (output.symm j) = (B.cycle j).witness ⟨e, he⟩

namespace Routing

variable {P n d M} {B : History P n d M} {e : Edge B.vertices} (R : Routing B e)

/-- Extract an opening from the actual verified full response basis. The
representative records only the relabeled graph, so the full witnesses may
vary within the retained adjacency history. -/
def ofFullResponse (input output : Equiv.Perm (Fin d)) (bit : Fin d → Bool)
    (witness : Fin d → Message) (full : Fin d → FullResponse B.vertices)
    (zero : relabelGraph B.full.π B.graph e = false)
    (verified : ∀ j, B.state j ≠ 0 →
      checkFull P n B.graph B.transcripts (full j) = true)
    (matrix : ∀ j, B.state j ≠ 0 →
      relabelGraph (full j).π B.graph = relabelGraph B.full.π B.graph)
    (extract : ∀ j, B.state (input j) ≠ 0 →
      bit j = relabelGraph (full (input j)).π B.graph e ∧ witness j = (full (input j)).witness e)
    (swap : ∀ j (he : e ∈ (B.cycle j).cycle),
      bit (output.symm j) = true ∧ witness (output.symm j) = (B.cycle j).witness ⟨e, he⟩) :
    Routing B e where
  input := input
  output := output
  bit := bit
  witness := witness
  source j hj := by
    obtain ⟨hb, hw⟩ := extract j hj
    have he := (congrFun (matrix (input j) hj) e).trans zero
    have hv := (of_decide_eq_true (verified (input j) hj)) e
    exact ⟨hb.trans he, by simpa only [hw, he] using hv⟩
  target := swap

def circuit (U : unitaryGroup (Fin d) ℂ) : ControlledOpening.Circuit P n where
  dim := d
  transcript := B.transcripts e
  bit := R.bit
  witness := R.witness
  origin := false
  U := reindexUnitary U R.output R.input
  ψ := B.state ∘ R.input
  subnormalized := by
    rw [← sum_born]
    change (∑ j, born B.state (R.input j)) ≤ 1
    exact (Equiv.sum_comp R.input (born B.state)).trans_le
      ((sum_born _).trans_le B.subnormalized)
  supported j hj := by
    by_contra hz
    obtain ⟨hb, hv⟩ := R.source j hz
    simp [hb, hv] at hj

theorem conflict_le (U : unitaryGroup (Fin d) ℂ) {i : Fin M} (hs : B.slot e = i) :
    (∑ j, if (B.record j).edgeConflict P n i then born ((U : Operator d) *ᵥ B.state) j else 0) ≤
      (R.circuit U).edgeControl.transition := by
  rw [transition_coordinates]
  let weights (j : Fin d) : ℝ :=
    if opposite (R.circuit U) j then
      born (((R.circuit U).U : Operator (R.circuit U).dim) *ᵥ (R.circuit U).ψ) j else 0
  change _ ≤ ∑ j, weights j
  have hw := R.output.symm.sum_comp weights
  rw [← hw]
  apply Finset.sum_le_sum
  intro j _
  have hevol : (((R.circuit U).U : Operator (R.circuit U).dim) *ᵥ (R.circuit U).ψ)
      (R.output.symm j) = ((U : Operator d) *ᵥ B.state) j :=
    reindex_evolved U R.output R.input B.state j
  cases hj : (B.record j).edgeConflict P n i
  · simpa only [hj, Bool.false_eq_true, ite_false] using
      (show 0 ≤ weights (R.output.symm j) from by unfold weights born; split <;> positivity)
  · obtain ⟨edge, heSlot, _, _, hCycle⟩ :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp hj).2
    have heq : edge.val = e := B.slot.injective (heSlot.trans hs.symm)
    have hmem : e ∈ (B.cycle j).cycle := heq ▸ edge.property
    have hsub : (⟨e, hmem⟩ : ↥(B.cycle j).cycle) = edge := Subtype.ext heq.symm
    obtain ⟨hbit, hw⟩ := R.target j hmem
    have hop : opposite (R.circuit U) (R.output.symm j) = true := by
      change (P.verify n (B.transcripts e) (R.bit (R.output.symm j))
        (R.witness (R.output.symm j)) && (R.bit (R.output.symm j) == true)) = true
      have hvalid : P.verify n (B.transcripts e) true
          ((B.cycle j).witness ⟨e, hmem⟩) = true := by
        change P.verify n (B.transcripts edge.val) true ((B.cycle j).witness edge) = true at hCycle
        rw [hsub, ← heq]
        exact hCycle
      simp [hbit, hw, hvalid]
    simp [weights, hop, born, hevol]

end Routing

private def emptyCircuit (P : BitProtocol) (n : ℕ) : ControlledOpening.Circuit P n where
  dim := 0
  transcript := []
  bit := Fin.elim0
  witness := Fin.elim0
  origin := false
  U := 1
  ψ := Fin.elim0
  supported j := j.elim0
  subnormalized := by rw [← sum_born]; simp

private theorem empty_transition (P : BitProtocol) (n : ℕ) :
    (emptyCircuit P n).edgeControl.transition = 0 := by
  rw [transition_coordinates]
  exact Finset.sum_empty

/-- A finite classical mixture of the measured adjacency histories, sharing
the unitary that restores the workspace and runs the cycle response. -/
structure Data (P : BitProtocol) (n d M : ℕ) where
  size : ℕ
  history : Fin size → History P n d M
  weight : Fin size → ℝ
  nonneg : ∀ h, 0 ≤ weight h
  mass : ∑ h, weight h ≤ 1
  U : unitaryGroup (Fin d) ℂ
  route : ∀ h e, relabelGraph (history h).full.π (history h).graph e = false →
    Routing (history h) e

private def completeLaw {k : ℕ} (w : Fin k → ℝ) (hn : ∀ x, 0 ≤ w x)
    (h : ∑ x, w x ≤ 1) : PMF (Option (Fin k)) :=
  PMF.ofFintype (fun
    | none => ENNReal.ofReal (1 - ∑ x, w x)
    | some x => ENNReal.ofReal (w x)) (by
      rw [Fintype.sum_option, ← ENNReal.ofReal_sum_of_nonneg (fun x _ => hn x),
        ← ENNReal.ofReal_add (sub_nonneg.mpr h) (Finset.sum_nonneg fun x _ => hn x),
        sub_add_cancel, ENNReal.ofReal_one])

namespace Data

variable {P n d M} (D : Data P n d M)

def evolved (h : Fin D.size) : Fin d → ℂ :=
  (D.U : Operator d) *ᵥ (D.history h).state

private def index : Fin (Fintype.card (Fin D.size × Fin d)) ≃ Fin D.size × Fin d :=
  (Fintype.equivFin _).symm

private def outcomeWeight (x : Fin (Fintype.card (Fin D.size × Fin d))) : ℝ :=
  D.weight (D.index x).1 * born (D.evolved (D.index x).1) (D.index x).2

private theorem outcomeWeight_nonneg (x : Fin (Fintype.card (Fin D.size × Fin d))) :
    0 ≤ D.outcomeWeight x :=
  mul_nonneg (D.nonneg _) (sq_nonneg _)

private theorem outcomeWeight_sum : ∑ x, D.outcomeWeight x ≤ 1 := by
  let f (z : Fin D.size × Fin d) := D.weight z.1 * born (D.evolved z.1) z.2
  change (∑ x, f (D.index x)) ≤ 1
  rw [D.index.sum_comp, Fintype.sum_prod_type]
  dsimp only [f]
  refine le_trans (Finset.sum_le_sum fun h _ => ?_) D.mass
  rw [← Finset.mul_sum]
  have hb : (∑ j, born (D.evolved h) j) ≤ 1 := by
    rw [evolved, sum_born_unitary, sum_born]
    exact (D.history h).subnormalized
  exact (mul_le_mul_of_nonneg_left hb (D.nonneg h)).trans_eq (mul_one _)

/-- Each measured coordinate receives its unconditioned Born probability.
The residual probability is the explicit abort outcome. -/
def measured : MeasuredRecordLaw M where
  outcomes := Fintype.card (Fin D.size × Fin d)
  law := completeLaw D.outcomeWeight D.outcomeWeight_nonneg D.outcomeWeight_sum
  record x := (D.history (D.index x).1).record (D.index x).2

theorem eventMass (p : MeasuredRecord M → Bool) : D.measured.eventMass p =
    ∑ h, D.weight h * ∑ j, if p ((D.history h).record j) then born (D.evolved h) j else 0 := by
  have hw (x) : (D.measured.law (some x)).toReal = D.outcomeWeight x := by
    change (ENNReal.ofReal (D.outcomeWeight x)).toReal = D.outcomeWeight x
    exact ENNReal.toReal_ofReal (D.outcomeWeight_nonneg x)
  unfold MeasuredRecordLaw.eventMass
  simp only [hw]
  let f (z : Fin D.size × Fin d) :=
    if p ((D.history z.1).record z.2) then D.weight z.1 * born (D.evolved z.1) z.2 else 0
  change (∑ x, f (D.index x)) = _
  rw [D.index.sum_comp, Fintype.sum_prod_type]
  dsimp only [f]
  simp only [Finset.mul_sum, mul_ite, mul_zero]

private def selectedCircuit (i : Fin M) (h : Fin D.size) : ControlledOpening.Circuit P n := by
  classical
  exact if hz : (D.history h).zeroSlot i then
    (D.route h (Classical.choose hz) (Classical.choose_spec hz).2).circuit D.U
  else emptyCircuit P n

def recorded (i : Fin M) : NativeWireSoundness.Histories P n where
  size := D.size
  circuit := D.selectedCircuit i
  weight := D.weight
  nonneg := D.nonneg
  mass := D.mass

/-- A graph conflict is counted at a real slot whose recorded full bit is
zero. In that branch its cycle outcome is a valid opposite opening. -/
theorem transition (i : Fin M) : D.measured.conflictMass P n i ≤ (D.recorded i).transition := by
  classical
  unfold MeasuredRecordLaw.conflictMass NativeWireSoundness.Histories.transition recorded
  rw [D.eventMass]
  apply Finset.sum_le_sum
  intro h _
  apply mul_le_mul_of_nonneg_left _ (D.nonneg h)
  change _ ≤ (D.selectedCircuit i h).edgeControl.transition
  by_cases hz : (D.history h).zeroSlot i
  · rw [selectedCircuit, dite_eq_left hz]
    exact (D.route h (Classical.choose hz) (Classical.choose_spec hz).2).conflict_le D.U
      (Classical.choose_spec hz).1
  · rw [selectedCircuit, dite_eq_right hz, empty_transition]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro j _
    have hc : ((D.history h).record j).edgeConflict P n i = false := by
      apply Bool.eq_false_iff.mpr
      exact fun hc => hz ((D.history h).zeroSlot_of_conflict i j hc)
    simp [hc]

end Data

private theorem weighted_trace {d : ℕ} (E A : Operator d) (w : ℝ) :
    (E * (w : ℂ) • A).trace.re = w * (E * A).trace.re := by
  simp only [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

/-- Matrix semantics of the measured endpoint. The state is the classical
mixture of fully recorded histories. The continuation rotates to the basis
where its accepted cycle responses are measured. -/
structure Endpoint {P n d M} (D : Data P n d M)
    (accepted : EdgeDephasing.AcceptedData P n d M) where
  flag : Fin d → Bool
  state : accepted.hybridState M =
    ∑ h, (D.weight h : ℂ) • outer (D.history h).state
  effect : accepted.effect =
    (D.U : Operator d)ᴴ * EdgeDephasing.selectionProjector flag * (D.U : Operator d)
  decode : ∀ h j, D.evolved h j ≠ 0 → flag j = (D.history h).accept j

theorem Endpoint.last {P n d M} {D : Data P n d M}
    {accepted : EdgeDephasing.AcceptedData P n d M} (L : Endpoint D accepted) :
    accepted.hybrid M = D.measured.jointMass P n := by
  unfold EdgeDephasing.AcceptedData.hybrid MeasuredRecordLaw.jointMass
  rw [L.state, L.effect, D.eventMass, Finset.mul_sum, trace_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro h _
  rw [weighted_trace]
  congr 1
  have htrace : (((D.U : Operator d)ᴴ * EdgeDephasing.selectionProjector L.flag * D.U.val) *
      outer (D.history h).state).trace =
      (EdgeDephasing.selectionProjector L.flag * outer (D.evolved h)).trace := by
    rw [Data.evolved, ← conjugate_outer]
    simpa only [Matrix.mul_assoc] using
      (trace_mul_comm (D.U : Operator d)ᴴ
        (EdgeDephasing.selectionProjector L.flag * (D.U : Operator d) *
          outer (D.history h).state))
  rw [htrace, trace_selected_outer]
  apply Finset.sum_congr rfl
  intro j _
  rw [(D.history h).jointAccept]
  by_cases hj : D.evolved h j = 0
  · simp [born, hj]
  · rw [L.decode h j hj]

def basisPattern {P n d M} (A : EdgeDephasing.AcceptedData P n d M)
    (j : Fin d) : Fin M → Bool :=
  fun i => A.labels.measuredBit i j

private theorem hybrid_entry {P n d M} (A : EdgeDephasing.AcceptedData P n d M)
    (k : ℕ) (a b : Fin d) :
    A.hybridState k a b =
      if ∀ i < k, A.stepLabel i a = A.stepLabel i b then A.state a b else 0 := by
  classical
  induction k with
  | zero => simp [EdgeDephasing.AcceptedData.hybridState]
  | succ k ih =>
    change (if A.stepLabel k a = A.stepLabel k b then A.hybridState k a b else 0) = _
    rw [ih]
    have h : (∀ i < k + 1, A.stepLabel i a = A.stepLabel i b) ↔
        (∀ i < k, A.stepLabel i a = A.stepLabel i b) ∧
          A.stepLabel k a = A.stepLabel k b := by
      refine ⟨fun h => ⟨fun i hi => h i (by omega), h k (by omega)⟩, ?_⟩
      intro h i hi
      obtain hi | rfl : i < k ∨ i = k := by omega
      · exact h.1 i hi
      · exact h.2
    by_cases hstep : A.stepLabel k a = A.stepLabel k b <;>
      simp only [h, hstep, and_true, and_false, ite_true, ite_false]

private theorem fully_measured_entry {P n d M} (A : EdgeDephasing.AcceptedData P n d M)
    (a b : Fin d) :
    A.hybridState M a b = if basisPattern A a = basisPattern A b then A.state a b else 0 := by
  rw [hybrid_entry]
  have h : (∀ i < M, A.stepLabel i a = A.stepLabel i b) ↔
      basisPattern A a = basisPattern A b := by
    refine ⟨?_, ?_⟩
    · intro hs
      funext i
      simpa [EdgeDephasing.AcceptedData.stepLabel, basisPattern, i.isLt] using hs i i.isLt
    · intro hs i hi
      simpa [EdgeDephasing.AcceptedData.stepLabel, basisPattern, hi] using
        congrFun hs ⟨i, hi⟩
  simp only [h]

/-- The fully recorded bits of a verified representative, with false in
slots beyond the graph's actual edges. -/
def History.pattern {P n d M} (B : History P n d M) (i : Fin M) : Bool := by
  classical
  exact decide (∃ e, B.slot e = i ∧ relabelGraph B.full.π B.graph e = true)

theorem History.pattern_at {P n d M} (B : History P n d M) (e : Edge B.vertices) :
    B.pattern (B.slot e) = relabelGraph B.full.π B.graph e := by
  unfold History.pattern
  cases hbit : relabelGraph B.full.π B.graph e
  · apply decide_eq_false
    rintro ⟨f, hf, h⟩
    have he := B.slot.injective hf
    cases he
    simp_all
  · exact decide_eq_true ⟨e, rfl, hbit⟩

theorem History.pattern_missing {P n d M} (B : History P n d M) (i : Fin M)
    (missing : ∀ e, B.slot e ≠ i) : B.pattern i = false := by
  unfold History.pattern
  exact decide_eq_false fun ⟨e, he, _⟩ => missing e he

/-- An accepted pure-state mixture before measuring the adjacency entries.
Each retained history is the coordinate slice for one outcome, with its
normalization tracked in the original probability. Zero slices may be
omitted. The graph representative determines the retained bits. -/
structure Preparation {P n d M} (D : Data P n d M)
    (A : EdgeDephasing.AcceptedData P n d M) where
  size : ℕ
  vector : Fin size → Fin d → ℂ
  weight : Fin size → ℝ
  original : A.state = ∑ k, (weight k : ℂ) • outer (vector k)
  parent : Fin D.size → Fin size
  scale : Fin D.size → ℝ
  slice : ∀ h j, (D.history h).state j =
    if basisPattern A j = (D.history h).pattern then (scale h : ℂ) * vector (parent h) j else 0
  scaling : ∀ h, D.weight h * (scale h) ^ 2 = weight (parent h)
  unique : Function.Injective (fun h => (parent h, (D.history h).pattern))
  covers : ∀ k j, vector k j ≠ 0 →
    ∃ h, parent h = k ∧ (D.history h).pattern = basisPattern A j

namespace Preparation

variable {P n d M} {D : Data P n d M} {A : EdgeDephasing.AcceptedData P n d M}
  (Q : Preparation D A)

private theorem entry (h : Fin D.size) (a b : Fin d) :
    ((D.weight h : ℂ) • outer (D.history h).state) a b =
      if basisPattern A a = (D.history h).pattern ∧ basisPattern A b = (D.history h).pattern then
        ((Q.weight (Q.parent h) : ℂ) • outer (Q.vector (Q.parent h))) a b else 0 := by
  have hc : (D.weight h : ℂ) * (Q.scale h : ℂ) ^ 2 = (Q.weight (Q.parent h) : ℂ) := by
    exact_mod_cast Q.scaling h
  by_cases ha : basisPattern A a = (D.history h).pattern <;>
    by_cases hb : basisPattern A b = (D.history h).pattern <;>
    simp only [Matrix.smul_apply, smul_eq_mul, outer, vecMulVec_apply, Pi.star_apply,
      Q.slice, ha, hb, and_self, false_and, and_false, ite_true, ite_false,
      star_zero, zero_mul, mul_zero]
  rw [star_mul, show star (Q.scale h : ℂ) = (Q.scale h : ℂ) by simp, ← hc]
  ring

/-- Successive dephasings keep precisely the same-pattern matrix entries,
which are the weighted outer products of the retained outcome slices. -/
theorem measuredState (Q : Preparation D A) : A.hybridState M =
    ∑ h, (D.weight h : ℂ) • outer (D.history h).state := by
  classical
  ext a b : 1
  rw [fully_measured_entry, Q.original]
  simp only [Matrix.sum_apply, Q.entry]
  by_cases hp : basisPattern A a = basisPattern A b
  · rw [ite_eq_left hp, ← Finset.sum_fiberwise Finset.univ Q.parent]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hz : Q.vector k a = 0
    · have hz' : ((Q.weight k : ℂ) • outer (Q.vector k)) a b = 0 := by
        simp [outer, vecMulVec_apply, Matrix.smul_apply, hz]
      rw [hz']
      symm
      apply Finset.sum_eq_zero
      intro g hg
      have hparent := (Finset.mem_filter.mp hg).2
      simp [hparent, hz']
    · obtain ⟨h, hk, hpat⟩ := Q.covers k a hz
      rw [Finset.sum_eq_single h]
      · simp [hk, hpat, hp]
      · intro g hg hne
        have hparent := (Finset.mem_filter.mp hg).2
        have hneq : basisPattern A a ≠ (D.history g).pattern := by
          intro he
          exact hne (Q.unique (Prod.ext (hparent.trans hk.symm) (he.symm.trans hpat.symm)))
        simp [hneq]
      · intro hnot
        exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)).elim
  · rw [ite_eq_right hp]
    symm
    apply Finset.sum_eq_zero
    intro h _
    apply ite_eq_right
    exact fun hh => hp (hh.1.trans hh.2.symm)

end Preparation

def Endpoint.ofPreparation {P n d M} {D : Data P n d M}
    {A : EdgeDephasing.AcceptedData P n d M} (Q : Preparation D A) (flag : Fin d → Bool)
    (effect : A.effect =
      (D.U : Operator d)ᴴ * EdgeDephasing.selectionProjector flag * (D.U : Operator d))
    (decode : ∀ h j, D.evolved h j ≠ 0 → flag j = (D.history h).accept j) : Endpoint D A :=
  ⟨flag, Q.measuredState, effect, decode⟩

open scoped MatrixOrder Matrix.Norms.L2Operator

private def cut {d : ℕ} {κ : Type*} [DecidableEq κ] (label : Fin d → κ) (k : κ)
    (v : Fin d → ℂ) (j : Fin d) : ℂ :=
  if label j = k then v j else 0

private def vectorMass {d : ℕ} (v : Fin d → ℂ) : ℝ :=
  ‖(toLp 2 v : OpeningSpace d)‖ ^ 2

private theorem trace_outer_mass {d : ℕ} (v : Fin d → ℂ) :
    (outer v).trace.re = vectorMass v := by
  rw [vectorMass, ← sum_born]
  simpa only [ite_true, EdgeDephasing.selectionProjector, diagonal_one, one_mul] using
    trace_selected_outer (fun _ => true) v

private theorem cut_mass_sum {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (label : Fin d → κ) (v : Fin d → ℂ) :
    ∑ k, vectorMass (cut label k v) = vectorMass v := by
  simp only [vectorMass, ← sum_born]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single_of_mem (label j) (Finset.mem_univ _)]
  · simp [born, cut]
  · intro k _ h
    simp [born, cut, h.symm]

/-- The public graph and transcript register is already classical. Restricting
the square-root columns to these blocks keeps their full density matrix. -/
structure ClassicalBlocks {P n d M} (A : EdgeDephasing.AcceptedData P n d M) where
  size : ℕ
  key : Fin d → Fin size
  classical : ∀ a b, key a ≠ key b → A.state a b = 0

namespace ClassicalBlocks

variable {P n d M} {A : EdgeDephasing.AcceptedData P n d M} (L : ClassicalBlocks A)

abbrev Parent := Fin d × Fin L.size

private def root (_ : ClassicalBlocks A) : Operator d := CFC.sqrt A.state

private theorem factor : L.root * L.rootᴴ = A.state := by
  have hs : L.rootᴴ = L.root := (CFC.sqrt_nonneg A.state).posSemidef.1
  rw [hs, ← sq, root, CFC.sq_sqrt _ A.statePos.nonneg]

/-- A square-root column restricted to a fixed public history. -/
def source (k : L.Parent) : Fin d → ℂ :=
  cut L.key k.2 (fun j => L.root j k.1)

private theorem source_matrix : A.state = ∑ k : L.Parent, outer (L.source k) := by
  ext a b : 1
  simp only [Matrix.sum_apply, Fintype.sum_prod_type, outer, vecMulVec_apply, Pi.star_apply]
  by_cases h : L.key a = L.key b
  · have hk (j : Fin d) :
        (∑ p, L.source (j, p) a * star (L.source (j, p) b)) =
          L.root a j * star (L.root b j) := by
      rw [Finset.sum_eq_single_of_mem (L.key a) (Finset.mem_univ _)]
      · simp [source, cut, h.symm]
      · intro p _ hp
        simp [source, cut, hp.symm]
    rw [Finset.sum_congr rfl (fun j _ => hk j)]
    rw [← L.factor, Matrix.mul_apply]
    rfl
  · rw [L.classical a b h]
    symm
    apply Finset.sum_eq_zero
    intro j _
    apply Finset.sum_eq_zero
    intro p _
    by_cases hp : L.key a = p
    · have hq : L.key b ≠ p := fun he => h (hp.trans he.symm)
      simp [source, cut, hq]
    · simp [source, cut, hp]

private def rawSlice (x : L.Parent × (Fin M → Bool)) : Fin d → ℂ :=
  cut (basisPattern A) x.2 (L.source x.1)

/-- A nonzero outcome of measuring the full adjacency array in one fixed
public history and one column of the purification. -/
abbrev Slice := {x : L.Parent × (Fin M → Bool) // L.rawSlice x ≠ 0}

instance : Fintype L.Slice := by
  classical
  exact Subtype.fintype _

def sliceParent (x : L.Slice) : L.Parent := x.val.1

def slicePattern (x : L.Slice) : Fin M → Bool := x.val.2

abbrev PublicKey := Fin L.size × (Fin M → Bool)

def sliceKey (x : L.Slice) : L.PublicKey := ((L.sliceParent x).2, L.slicePattern x)

/-- The unconditioned density of a public history is obtained by measuring
its public key and full adjacency pattern directly in the accepted state. -/
def publicDensity (k : L.PublicKey) : Operator d := by
  classical
  exact EdgeDephasing.selection (fun j => decide (L.key j = k.1 ∧ basisPattern A j = k.2)) A.state

def sliceNorm (x : L.Slice) : ℝ := ‖(toLp 2 (L.rawSlice x.val) : OpeningSpace d)‖

def sliceWeight (x : L.Slice) : ℝ := L.sliceNorm x ^ 2

private theorem sliceNorm_ne (x : L.Slice) : L.sliceNorm x ≠ 0 := by
  intro h
  exact x.property ((toLp_injective 2) (norm_eq_zero.mp h))

def sliceState (x : L.Slice) : Fin d → ℂ := ((L.sliceNorm x)⁻¹ : ℝ) • L.rawSlice x.val

private theorem sliceState_norm (x : L.Slice) :
    ‖(toLp 2 (L.sliceState x) : OpeningSpace d)‖ = 1 := by
  have hx : 0 ≤ (L.sliceNorm x)⁻¹ := inv_nonneg.mpr (norm_nonneg _)
  rw [sliceState, toLp_smul, norm_smul, Real.norm_of_nonneg hx, ← sliceNorm,
    inv_mul_cancel₀ (L.sliceNorm_ne x)]

private theorem raw_support (x : L.Slice) (j : Fin d) (hj : L.rawSlice x.val j ≠ 0) :
    L.key j = (L.sliceParent x).2 ∧ basisPattern A j = L.slicePattern x ∧ A.state j j ≠ 0 := by
  classical
  have hp : basisPattern A j = L.slicePattern x := by
    by_contra hm
    exact hj (ite_eq_right hm)
  have hn : L.source (L.sliceParent x) j ≠ 0 := by
    change (if basisPattern A j = L.slicePattern x then L.source (L.sliceParent x) j else 0) ≠ 0 at hj
    simpa only [hp, ite_true] using hj
  have hk : L.key j = (L.sliceParent x).2 := by
    by_contra hm
    exact hn (ite_eq_right hm)
  have hroot : L.root j (L.sliceParent x).1 ≠ 0 := by
    simpa only [source, cut, hk, ite_true] using hn
  refine ⟨hk, hp, ?_⟩
  have hdiag : (A.state j j).re = ∑ k, born (L.root j) k := by
    rw [← L.factor, Matrix.mul_apply, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.conjTranspose_apply]
    change ((L.root j k) * (starRingEnd ℂ) (L.root j k)).re = _
    rw [born, Complex.sq_norm, mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  have hpos : 0 < born (L.root j) (L.sliceParent x).1 := by
    unfold born
    exact sq_pos_of_pos (norm_pos_iff.mpr hroot)
  exact fun hz => by
    have hs := Finset.single_le_sum (fun k _ => sq_nonneg ‖L.root j k‖)
      (Finset.mem_univ (L.sliceParent x).1)
    rw [hz, Complex.zero_re] at hdiag
    change born (L.root j) (L.sliceParent x).1 ≤ ∑ k, born (L.root j) k at hs
    linarith only [hs, hdiag, hpos]

theorem slice_has_coordinate (x : L.Slice) :
    ∃ j, L.key j = (L.sliceParent x).2 ∧ basisPattern A j = L.slicePattern x ∧ A.state j j ≠ 0 := by
  classical
  have h : ∃ j, L.rawSlice x.val j ≠ 0 := by
    by_contra! h
    exact x.property (funext h)
  obtain ⟨j, hj⟩ := h
  exact ⟨j, L.raw_support x j hj⟩

theorem sliceState_support (x : L.Slice) (j : Fin d) (hj : L.sliceState x j ≠ 0) :
    L.key j = (L.sliceParent x).2 ∧ basisPattern A j = L.slicePattern x ∧ A.state j j ≠ 0 := by
  apply L.raw_support x j
  intro hz
  apply hj
  simp [sliceState, Pi.smul_apply, hz]

/-- A continuation that preserves the public graph and transcript key keeps
every nonzero output coordinate in the same classical history. -/
theorem evolved_key (U : Operator d) (targetKey : Fin d → Fin L.size)
    (preserves : ∀ i j, U i j ≠ 0 → targetKey i = L.key j)
    (x : L.Slice) (i : Fin d) (hi : (U *ᵥ L.sliceState x) i ≠ 0) :
    targetKey i = (L.sliceParent x).2 := by
  by_contra h
  apply hi
  unfold Matrix.mulVec dotProduct
  apply Finset.sum_eq_zero
  intro j _
  change U i j * L.sliceState x j = 0
  by_cases hz : L.sliceState x j = 0
  · rw [hz, mul_zero]
  · have hk := (L.sliceState_support x j hz).1
    have hu : U i j = 0 := by
      by_contra hu
      exact h ((preserves i j hu).trans hk)
    rw [hu, zero_mul]

theorem sliceWeight_trace : ∑ x : L.Slice, L.sliceWeight x = A.state.trace.re := by
  classical
  let f (x : L.Parent × (Fin M → Bool)) := vectorMass (L.rawSlice x)
  have hf (x : L.Parent × (Fin M → Bool)) (hz : L.rawSlice x = 0) : f x = 0 := by
    simp [f, vectorMass, hz]
  have he : (∑ x : L.Slice, L.sliceWeight x) = ∑ x : L.Parent × (Fin M → Bool), f x := by
    change (∑ x : L.Slice, f x.val) = _
    rw [← Finset.sum_subtype (Finset.univ.filter (fun x => L.rawSlice x ≠ 0))
      (by intro x; simp) f, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : L.rawSlice x = 0 <;> simp [h, hf]
  rw [he, Fintype.sum_prod_type]
  have hg : (∑ r, ∑ p, f (r, p)) = ∑ r, vectorMass (L.source r) :=
    Finset.sum_congr rfl (fun r _ => cut_mass_sum (basisPattern A) (L.source r))
  rw [hg]
  simp only [← trace_outer_mass, ← Complex.re_sum, ← Matrix.trace_sum]
  rw [← L.source_matrix]

theorem sliceWeight_sum : ∑ x : L.Slice, L.sliceWeight x ≤ 1 :=
  L.sliceWeight_trace.trans_le A.traceLeOne

private theorem normalized_outer (x : L.Slice) :
    (L.sliceWeight x : ℂ) • outer (L.sliceState x) = outer (L.rawSlice x.val) := by
  have hr : L.sliceNorm x ^ 2 * (L.sliceNorm x)⁻¹ ^ 2 = (1 : ℝ) := by
    rw [← mul_pow, mul_inv_cancel₀ (L.sliceNorm_ne x), one_pow]
  have hc : (L.sliceWeight x : ℂ) * (↑((L.sliceNorm x)⁻¹) : ℂ) ^ 2 = 1 := by
    unfold sliceWeight
    exact_mod_cast hr
  ext a b : 1
  simp only [sliceState, outer, vecMulVec_apply, Pi.star_apply, Pi.smul_apply,
    Matrix.smul_apply, smul_eq_mul, Complex.real_smul, star_mul]
  rw [show star (↑((L.sliceNorm x)⁻¹) : ℂ) = (↑((L.sliceNorm x)⁻¹) : ℂ) by simp]
  calc
    _ = ((L.sliceWeight x : ℂ) * (↑((L.sliceNorm x)⁻¹) : ℂ) ^ 2) *
        (L.rawSlice x.val a * star (L.rawSlice x.val b)) := by ring
    _ = _ := by rw [hc, one_mul]

private theorem publicDensity_columns (k : L.PublicKey) :
    L.publicDensity k = ∑ j, outer (L.rawSlice ((j, k.1), k.2)) := by
  classical
  ext a b : 1
  simp only [publicDensity, EdgeDephasing.selection, Matrix.sum_apply, outer, vecMulVec_apply,
    Pi.star_apply, rawSlice, source, cut]
  by_cases hka : L.key a = k.1 <;> by_cases hpa : basisPattern A a = k.2 <;>
    by_cases hkb : L.key b = k.1 <;> by_cases hpb : basisPattern A b = k.2 <;>
    simp only [hka, hpa, hkb, hpb, and_self, false_and, and_false, decide_true,
      decide_false, Bool.true_and, Bool.false_and, Bool.false_eq_true, ite_true, ite_false,
      star_zero, zero_mul, mul_zero, Finset.sum_const_zero]
  rw [← L.factor, Matrix.mul_apply]
  rfl

/-- The weighted pure coordinates equal the actual measured mixed density.
The controller only needs the public key and measured bits to obtain it. -/
theorem publicDensity_eq (k : L.PublicKey) :
    L.publicDensity k = ∑ x : {x : L.Slice // L.sliceKey x = k},
      (L.sliceWeight x.val : ℂ) • outer (L.sliceState x.val) := by
  classical
  simp only [L.normalized_outer]
  let g (x : L.Parent × (Fin M → Bool)) : Operator d :=
    if (x.1.2, x.2) = k then outer (L.rawSlice x) else 0
  have outer_zero : outer (0 : Fin d → ℂ) = 0 := by
    ext a b : 1
    simp [outer, vecMulVec_apply]
  rw [← Finset.sum_subtype (Finset.univ.filter (fun x : L.Slice => L.sliceKey x = k))
    (by intro x; simp) (fun x => outer (L.rawSlice x.val)), Finset.sum_filter]
  change L.publicDensity k = ∑ x : L.Slice, g x.val
  rw [← Finset.sum_subtype (Finset.univ.filter (fun x => L.rawSlice x ≠ 0))
    (by intro x; simp) g, Finset.sum_filter]
  have hzero : (∑ x : L.Parent × (Fin M → Bool), if L.rawSlice x ≠ 0 then g x else 0)
      = ∑ x, g x := by
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : L.rawSlice x = 0 <;> simp [hx, g, outer_zero]
  rw [hzero, L.publicDensity_columns, Fintype.sum_prod_type]
  have hin (j : L.Parent) :
      (∑ p, g (j, p)) = if j.2 = k.1 then outer (L.rawSlice (j, k.2)) else 0 := by
    rw [Finset.sum_eq_single_of_mem k.2 (Finset.mem_univ _)]
    · have he : (j.2, k.2) = k ↔ j.2 = k.1 :=
        ⟨congrArg Prod.fst, fun h => Prod.ext h rfl⟩
      simp [g, he]
    · intro p _ hp
      exact ite_eq_right (fun he => hp (congrArg Prod.snd he))
  rw [Finset.sum_congr rfl (fun j _ => hin j), Fintype.sum_prod_type]
  symm
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single_of_mem k.1 (Finset.mem_univ _)]
  · simp
  · intro p _ hp
    simp only [hp, ite_false]

theorem publicDensity_trace (k : L.PublicKey) :
    (L.publicDensity k).trace.re = ∑ x : {x : L.Slice // L.sliceKey x = k}, L.sliceWeight x.val := by
  rw [L.publicDensity_eq, trace_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, trace_outer_mass, vectorMass, L.sliceState_norm, one_pow, mul_one]

/-- Extract the submitted registers by one permutation of the measured
mixed state. The positive trace is the public outcome probability. -/
theorem publicDensity_reindex {r : ℕ} (k : L.PublicKey) (input : Fin r → Fin d) (q : ℝ) :
    (↑q⁻¹ : ℂ) • (L.publicDensity k).submatrix input input =
      ∑ x : {x : L.Slice // L.sliceKey x = k},
        (↑(L.sliceWeight x.val / q) : ℂ) • outer (L.sliceState x.val ∘ input) := by
  rw [L.publicDensity_eq]
  ext a b : 1
  simp only [Matrix.smul_apply, Matrix.submatrix_apply, Matrix.sum_apply, smul_eq_mul,
    Finset.mul_sum, outer, vecMulVec_apply, Pi.star_apply, Function.comp_apply]
  apply Finset.sum_congr rfl
  intro x _
  rw [Complex.ofReal_div, div_eq_mul_inv, Complex.ofReal_inv]
  ring

private def parentIndex : Fin (Fintype.card L.Parent) ≃ L.Parent :=
  (Fintype.equivFin _).symm

def sliceIndex : Fin (Fintype.card L.Slice) ≃ L.Slice :=
  (Fintype.equivFin _).symm

/-- Retain the actual metadata and response decoding, using the normalized
coordinate slice as the source state for a controlled opening. -/
def history (x : L.Slice) (metadata : History P n d M) : History P n d M :=
  { metadata with
    state := L.sliceState x
    subnormalized := by rw [L.sliceState_norm]; norm_num }

def data (U : unitaryGroup (Fin d) ℂ) (metadata : L.Slice → History P n d M)
    (route : ∀ x e, relabelGraph (metadata x).full.π (metadata x).graph e = false →
      Routing (L.history x (metadata x)) e) : Data P n d M where
  size := Fintype.card L.Slice
  history h := L.history (L.sliceIndex h) (metadata (L.sliceIndex h))
  weight h := L.sliceWeight (L.sliceIndex h)
  nonneg _ := sq_nonneg _
  mass := (L.sliceIndex.sum_comp L.sliceWeight).trans_le L.sliceWeight_sum
  U := U
  route h := route (L.sliceIndex h)

/-- Form the preparation from the accepted density without choosing its
weights. The diagonal witness supplies the graph metadata for each slice. -/
def prepare (U : unitaryGroup (Fin d) ℂ) (metadata : L.Slice → History P n d M)
    (route : ∀ x e, relabelGraph (metadata x).full.π (metadata x).graph e = false →
      Routing (L.history x (metadata x)) e)
    (recorded : ∀ x, (metadata x).pattern = L.slicePattern x) :
    Preparation (L.data U metadata route) A where
  size := Fintype.card L.Parent
  vector k := L.source (L.parentIndex k)
  weight _ := 1
  original := by
    rw [L.source_matrix]
    simpa only [Complex.ofReal_one, one_smul] using
      (L.parentIndex.sum_comp (fun k => outer (L.source k))).symm
  parent h := L.parentIndex.symm (L.sliceParent (L.sliceIndex h))
  scale h := (L.sliceNorm (L.sliceIndex h))⁻¹
  slice h j := by
    classical
    let x := L.sliceIndex h
    change L.sliceState x j =
      if basisPattern A j = (metadata x).pattern then
        (↑(L.sliceNorm x)⁻¹ : ℂ) * L.source (L.parentIndex (L.parentIndex.symm (L.sliceParent x))) j
      else 0
    rw [Equiv.apply_symm_apply, recorded x]
    simp [sliceState, rawSlice, cut, sliceParent, slicePattern, Pi.smul_apply,
      Complex.real_smul]
  scaling h := by
    change L.sliceNorm (L.sliceIndex h) ^ 2 * (L.sliceNorm (L.sliceIndex h))⁻¹ ^ 2 = 1
    rw [← mul_pow, mul_inv_cancel₀ (L.sliceNorm_ne (L.sliceIndex h)), one_pow]
  unique := by
    intro a b he
    apply L.sliceIndex.injective
    apply Subtype.ext
    apply Prod.ext
    · exact L.parentIndex.symm.injective (congrArg Prod.fst he)
    · have hp := congrArg Prod.snd he
      change (metadata (L.sliceIndex a)).pattern = (metadata (L.sliceIndex b)).pattern at hp
      rw [recorded, recorded] at hp
      exact hp
  covers k j hj := by
    let x : L.Slice := ⟨(L.parentIndex k, basisPattern A j), fun hz =>
      hj (by simpa [rawSlice, cut] using congrFun hz j)⟩
    refine ⟨L.sliceIndex.symm x, ?_, ?_⟩
    · rw [Equiv.apply_symm_apply]
      exact L.parentIndex.symm_apply_apply k
    · change (metadata (L.sliceIndex (L.sliceIndex.symm x))).pattern = basisPattern A j
      rw [Equiv.apply_symm_apply, recorded]
      rfl

end ClassicalBlocks

/-- Native edge soundness using the graph event and the controlled opening
circuit at the same measured endpoint. -/
def Data.edges {P n d M} (D : Data P n d M) {T : ChallengeSoundness.Tests}
    (slots : 0 < M) (accepted : EdgeDephasing.AcceptedData P n d M)
    (first : accepted.hybrid 0 = T.joint) (endpoint : Endpoint D accepted) :
    NativeWireSoundness.Edges P n T M where
  slots := slots
  dim := d
  accepted := accepted
  recorded := D.recorded
  measured := D.measured
  first := first
  last := endpoint.last
  transition := D.transition

open scoped ComplexOrder

/-- The gates and opening labels fixed by an observed public history. The
operator may be executed on a mixed source without access to its purification. -/
structure ControlProgram (P : BitProtocol) (n : ℕ) where
  dim : ℕ
  transcript : Transcript
  bit : Fin dim → Bool
  witness : Fin dim → Message
  origin : Bool
  U : unitaryGroup (Fin dim) ℂ

namespace ControlProgram

variable {P n} (G : ControlProgram P n)

structure Input where
  state : Fin G.dim → ℂ
  subnormalized : ‖(toLp 2 state : OpeningSpace G.dim)‖ ^ 2 ≤ 1
  supported : ∀ i, (P.verify n G.transcript (G.bit i) (G.witness i) && (G.bit i == G.origin)) =
    false → state i = 0

def circuit (v : G.Input) : ControlledOpening.Circuit P n :=
  ⟨G.dim, G.transcript, G.bit, G.witness, G.origin, G.U, v.state, v.subnormalized, v.supported⟩

private def reference : OpeningTest :=
  (G.circuit ⟨0, by simp, by intros; rfl⟩).openingTest

abbrev controlDim : ℕ := Fintype.card (Fin G.dim ⊕ Fin G.dim)

private def pureState (v : G.Input) : Operator G.controlDim :=
  (G.circuit v).openingTest.state

private def pureChallenge (v : G.Input) (b : Bool) : Operator G.controlDim :=
  (G.circuit v).openingTest.challengeState P n b

private def commonEffect : Operator G.controlDim := G.reference.effect

private def withState (state : Operator G.controlDim) (positive : state.PosSemidef)
    (mass : state.trace.re ≤ 1) : OpeningTest :=
  { G.reference with
    state := state
    state_pos := positive
    trace_le_one := mass
    classical_state := fun _ _ h => (h rfl).elim }

private theorem withState_congr (S T : Operator G.controlDim) (h : S = T)
    (Spos : S.PosSemidef) (Smass : S.trace.re ≤ 1)
    (Tpos : T.PosSemidef) (Tmass : T.trace.re ≤ 1) :
    G.withState S Spos Smass = G.withState T Tpos Tmass := by
  subst T
  rfl

private def controlledState {ι : Type*} [Fintype ι] (v : ι → G.Input) (w : ι → ℝ) :
    Operator G.controlDim :=
  ∑ i, (w i : ℂ) • G.pureState (v i)

private theorem trace_weighted {d} (S : Operator d) (r : ℝ) :
    ((r : ℂ) • S).trace.re = r * S.trace.re := by
  simp only [trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

/-- A single controlled opening test for one public record. The state is
the image of the public source density under the common preparation. -/
def mixedTest {ι : Type*} [Fintype ι] (v : ι → G.Input) (w : ι → ℝ)
    (nonneg : ∀ i, 0 ≤ w i) (mass : ∑ i, w i ≤ 1) : OpeningTest :=
  G.withState (G.controlledState v w)
    (Matrix.posSemidef_sum _ fun i _ =>
      (G.circuit (v i)).openingTest.state_pos.smul (by
        exact Complex.nonneg_iff.mpr ⟨by simpa using nonneg i, by simp⟩))
    (by
      rw [controlledState, trace_sum, Complex.re_sum]
      exact (Finset.sum_le_sum fun i _ => by
        rw [trace_weighted]
        exact (mul_le_mul_of_nonneg_left (G.circuit (v i)).openingTest.trace_le_one
          (nonneg i)).trans_eq (mul_one _)).trans mass)

private theorem challengeState_mixed {ι : Type*} [Fintype ι] (v : ι → G.Input)
    (w : ι → ℝ) (nonneg : ∀ i, 0 ≤ w i) (mass : ∑ i, w i ≤ 1) (b : Bool) :
    (G.mixedTest v w nonneg mass).challengeState P n b =
      ∑ i, (w i : ℂ) • G.pureChallenge (v i) b := by
  ext a c : 1
  let a' : Fin G.controlDim := a
  let c' : Fin G.controlDim := c
  let ok := P.verify n (G.reference.transcript a') (G.reference.bit a') (G.reference.witness a') &&
    P.verify n (G.reference.transcript c') (G.reference.bit c') (G.reference.witness c') &&
    (!b || (G.reference.bit a' == G.reference.bit c'))
  change (if ok then (G.controlledState v w) a' c' else 0) =
    (∑ i, (w i : ℂ) • G.pureChallenge (v i) b) a' c'
  simp only [controlledState, Matrix.sum_apply, Matrix.smul_apply]
  change (if ok then _ else _) = ∑ i, (w i : ℂ) •
    (if ok then G.pureState (v i) a' c' else 0)
  cases ok <;> simp

theorem score_mixed {ι : Type*} [Fintype ι] (v : ι → G.Input)
    (w : ι → ℝ) (nonneg : ∀ i, 0 ≤ w i) (mass : ∑ i, w i ≤ 1) (b : Bool) :
    OpeningMixture.score (G.mixedTest v w nonneg mass) P n b =
      ∑ i, w i * OpeningMixture.score (G.circuit (v i)).openingTest P n b := by
  unfold OpeningMixture.score
  rw [G.challengeState_mixed]
  change (G.commonEffect * ∑ i, (w i : ℂ) • G.pureChallenge (v i) b).trace.re = _
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_smul, trace_weighted]
  rfl

private def coord : Fin G.controlDim ≃ (Fin G.dim ⊕ Fin G.dim) :=
  (Fintype.equivFin _).symm

/-- The rectangular preparation map before the common factor of
one over the square root of two from the control-qubit Hadamard gate. -/
def preparation : Matrix (Fin G.controlDim) (Fin G.dim) ℂ :=
  Matrix.of fun i => Sum.elim (1 : Operator G.dim) (G.U : Operator G.dim) (G.coord i)

private theorem preparation_mulVec (v : Fin G.dim → ℂ) :
    G.preparation *ᵥ v = (Sum.elim v ((G.U : Operator G.dim) *ᵥ v)) ∘ G.coord := by
  funext i
  simp only [preparation, Matrix.mulVec, dotProduct, Matrix.of_apply, Function.comp_apply]
  cases hs : G.coord i with
  | inl j =>
    change ((1 : Operator G.dim) *ᵥ v) j = v j
    exact congrFun (Matrix.one_mulVec v) j
  | inr j => rfl

def sourceDensity {ι : Type*} [Fintype ι] (v : ι → G.Input) (w : ι → ℝ) : Operator G.dim :=
  ∑ i, (w i : ℂ) • outer (v i).state

private theorem pureState_eq (v : G.Input) :
    G.pureState v = (1 / 2 : ℝ) • (G.preparation * outer v.state * G.preparationᴴ) := by
  rw [outer, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec,
    G.preparation_mulVec]
  rfl

/-- The test is the controlled preparation applied directly to a mixed
source. This equality uses the pure components only to establish the Born law. -/
theorem mixedState_eq {ι : Type*} [Fintype ι] (v : ι → G.Input)
    (w : ι → ℝ) (nonneg : ∀ i, 0 ≤ w i) (mass : ∑ i, w i ≤ 1) :
    (G.mixedTest v w nonneg mass).state =
      (1 / 2 : ℝ) • (G.preparation * G.sourceDensity v w * G.preparationᴴ) := by
  change G.controlledState v w = _
  rw [sourceDensity, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [G.pureState_eq, Matrix.mul_smul, Matrix.smul_mul]
  ext a b : 1
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
  ring

/-- Execute the controlled preparation on a given mixed density. Its
description has no register for any decomposition of that input. -/
def densityTest (ρ : Operator G.dim)
    (positive : ((1 / 2 : ℝ) • (G.preparation * ρ * G.preparationᴴ)).PosSemidef)
    (mass : ((1 / 2 : ℝ) • (G.preparation * ρ * G.preparationᴴ)).trace.re ≤ 1) :
    OpeningTest :=
  G.withState ((1 / 2 : ℝ) • (G.preparation * ρ * G.preparationᴴ)) positive mass

theorem mixedTest_eq_densityTest {ι : Type*} [Fintype ι] (v : ι → G.Input)
    (w : ι → ℝ) (nonneg : ∀ i, 0 ≤ w i) (mass : ∑ i, w i ≤ 1)
    (ρ : Operator G.dim) (density : G.sourceDensity v w = ρ)
    (positive : ((1 / 2 : ℝ) • (G.preparation * ρ * G.preparationᴴ)).PosSemidef)
    (trace : ((1 / 2 : ℝ) • (G.preparation * ρ * G.preparationᴴ)).trace.re ≤ 1) :
    G.mixedTest v w nonneg mass = G.densityTest ρ positive trace := by
  have hs : G.controlledState v w = (1 / 2 : ℝ) • (G.preparation * ρ * G.preparationᴴ) := by
    rw [← density]
    exact G.mixedState_eq v w nonneg mass
  unfold mixedTest densityTest
  exact G.withState_congr _ _ hs _ _ _ _

end ControlProgram

/-- Group the analytical pure components by a visible public record. The
program is indexed by the public record, and every hidden component runs
those same gates and opening registers. -/
structure PublicHistories {P n} (H : NativeWireSoundness.Histories P n) where
  size : ℕ
  key : Fin H.size → Fin size
  program : Fin size → ControlProgram P n
  input : ∀ k, {h // key h = k} → (program k).Input
  realizes : ∀ k (h : {h // key h = k}), H.circuit h.val = (program k).circuit (input k h)

namespace PublicHistories

variable {P n} {H : NativeWireSoundness.Histories P n} (Q : PublicHistories H)

def weight (k : Fin Q.size) : ℝ := ∑ h : {h // Q.key h = k}, H.weight h.val

theorem weight_nonneg (k : Fin Q.size) : 0 ≤ Q.weight k :=
  Finset.sum_nonneg fun h _ => H.nonneg h.val

theorem weight_mass : ∑ k, Q.weight k ≤ 1 :=
  (Fintype.sum_fiberwise Q.key H.weight).trans_le H.mass

def conditionalWeight (k : Fin Q.size) (h : {h // Q.key h = k}) : ℝ := H.weight h.val / Q.weight k

theorem conditionalWeight_nonneg (k : Fin Q.size) (h : {h // Q.key h = k}) :
    0 ≤ Q.conditionalWeight k h :=
  div_nonneg (H.nonneg h.val) (Q.weight_nonneg k)

theorem conditionalWeight_mass (k : Fin Q.size) : ∑ h, Q.conditionalWeight k h ≤ 1 := by
  simp only [conditionalWeight, ← Finset.sum_div]
  change Q.weight k / Q.weight k ≤ 1
  by_cases h : Q.weight k = 0
  · simp [h]
  · rw [div_self h]

def sourceDensity (k : Fin Q.size) : Operator (Q.program k).dim :=
  (Q.program k).sourceDensity (Q.input k) (Q.conditionalWeight k)

def mixedTest (k : Fin Q.size) : OpeningTest :=
  (Q.program k).mixedTest (Q.input k) (Q.conditionalWeight k)
    (Q.conditionalWeight_nonneg k) (Q.conditionalWeight_mass k)

def test : OpeningTest :=
  OpeningMixture.mix Q.mixedTest Q.weight Q.weight_nonneg Q.weight_mass

/-- Execute the public mixture with one mixed source per observed history. -/
def densityBased (source : ∀ k, Operator (Q.program k).dim)
    (positive : ∀ k, ((1 / 2 : ℝ) •
      ((Q.program k).preparation * source k * (Q.program k).preparationᴴ)).PosSemidef)
    (mass : ∀ k, ((1 / 2 : ℝ) •
      ((Q.program k).preparation * source k * (Q.program k).preparationᴴ)).trace.re ≤ 1) :
    OpeningTest :=
  OpeningMixture.mix (fun k => (Q.program k).densityTest (source k) (positive k) (mass k))
    Q.weight Q.weight_nonneg Q.weight_mass

theorem test_eq_densityBased (source : ∀ k, Operator (Q.program k).dim)
    (source_eq : ∀ k, Q.sourceDensity k = source k)
    (positive : ∀ k, ((1 / 2 : ℝ) •
      ((Q.program k).preparation * source k * (Q.program k).preparationᴴ)).PosSemidef)
    (mass : ∀ k, ((1 / 2 : ℝ) •
      ((Q.program k).preparation * source k * (Q.program k).preparationᴴ)).trace.re ≤ 1) :
    Q.test = Q.densityBased source positive mass := by
  have he : Q.mixedTest = fun k => (Q.program k).densityTest (source k) (positive k) (mass k) := by
    funext k
    exact (Q.program k).mixedTest_eq_densityTest (Q.input k) (Q.conditionalWeight k)
      (Q.conditionalWeight_nonneg k) (Q.conditionalWeight_mass k) (source k) (source_eq k)
      (positive k) (mass k)
  rw [test, he]
  rfl

theorem score (b : Bool) : OpeningMixture.score Q.test P n b = OpeningMixture.score H.test P n b := by
  rw [test, NativeWireSoundness.Histories.test, OpeningMixture.score_mix, OpeningMixture.score_mix]
  rw [← Fintype.sum_fiberwise Q.key (fun h => H.weight h *
    OpeningMixture.score (H.circuit h).openingTest P n b)]
  apply Finset.sum_congr rfl
  intro k _
  unfold mixedTest
  rw [ControlProgram.score_mixed, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  rw [Q.realizes k h, ← mul_assoc]
  congr 1
  by_cases hk : Q.weight k = 0
  · have hw : H.weight h.val = 0 := by
      have hb : H.weight h.val ≤ Q.weight k :=
        Finset.single_le_sum (f := fun x => H.weight x.val) (fun x _ => H.nonneg x.val)
          (Finset.mem_univ h)
      exact le_antisymm (hb.trans_eq hk) (H.nonneg h.val)
    simp [conditionalWeight, hk, hw]
  · rw [conditionalWeight, mul_comm, div_mul_cancel₀ _ hk]

end PublicHistories

namespace ClassicalBlocks

variable {P n d M} {A : EdgeDephasing.AcceptedData P n d M} (L : ClassicalBlocks A)

def publicIndex : Fin (Fintype.card L.PublicKey) ≃ L.PublicKey :=
  (Fintype.equivFin _).symm

theorem _root_.OwfCommit.RecordedConflict.ControlProgram.circuit_cast {κ : Type*}
    (program : κ → ControlProgram P n) {k k' : κ} (same : k = k')
    (x : (program k).Input) :
    (program k').circuit (cast (congrArg (fun j => (program j).Input) same) x) =
      (program k).circuit x := by
  cases same
  rfl

/-- The gate description is indexed by the public key and measured adjacency
bits. Only the analytical source vector is indexed by the hidden slice. -/
def publicHistories (U : unitaryGroup (Fin d) ℂ) (metadata : L.Slice → History P n d M)
    (route : ∀ x e, relabelGraph (metadata x).full.π (metadata x).graph e = false →
      Routing (L.history x (metadata x)) e) (i : Fin M)
    (program : L.PublicKey → ControlProgram P n)
    (input : ∀ x, (program (L.sliceKey x)).Input)
    (realizes : ∀ h, ((L.data U metadata route).recorded i).circuit h =
      (program (L.sliceKey (L.sliceIndex h))).circuit (input (L.sliceIndex h))) :
    PublicHistories ((L.data U metadata route).recorded i) where
  size := Fintype.card L.PublicKey
  key h := L.publicIndex.symm (L.sliceKey (L.sliceIndex h))
  program k := program (L.publicIndex k)
  input k h := cast (congrArg (fun j => (program j).Input)
    (L.publicIndex.symm_apply_eq.mp h.property)) (input (L.sliceIndex h.val))
  realizes k h := by
    exact (realizes h.val).trans
      (ControlProgram.circuit_cast program (L.publicIndex.symm_apply_eq.mp h.property)
        (input (L.sliceIndex h.val))).symm

private def publicFiber (k : Fin (Fintype.card L.PublicKey)) :
    {h : Fin (Fintype.card L.Slice) // L.publicIndex.symm (L.sliceKey (L.sliceIndex h)) = k} ≃
      {x : L.Slice // L.sliceKey x = L.publicIndex k} :=
  L.sliceIndex.subtypeEquiv fun _ => L.publicIndex.symm_apply_eq

private theorem input_cast_state {κ : Type*} (program : κ → ControlProgram P n)
    (extract : ∀ k, Fin (program k).dim → Fin d) {a b : κ} (same : a = b)
    (I : (program a).Input) (ψ : Fin d → ℂ) (h : I.state = ψ ∘ extract a) :
    ((cast (congrArg (fun j => (program j).Input) same) I).state :
      Fin (program b).dim → ℂ) = ψ ∘ extract b := by
  subst b
  exact h

/-- In a canonical public bucket, the test's source is the conditional
density measured in the actual accepted state, followed by the one
extractor specified by the visible key and adjacency bits. -/
theorem publicHistories_source (U : unitaryGroup (Fin d) ℂ)
    (metadata : L.Slice → History P n d M)
    (route : ∀ x e, relabelGraph (metadata x).full.π (metadata x).graph e = false →
      Routing (L.history x (metadata x)) e) (i : Fin M)
    (program : L.PublicKey → ControlProgram P n)
    (input : ∀ x, (program (L.sliceKey x)).Input)
    (realizes : ∀ h, ((L.data U metadata route).recorded i).circuit h =
      (program (L.sliceKey (L.sliceIndex h))).circuit (input (L.sliceIndex h)))
    (extract : ∀ k, Fin (program k).dim → Fin d)
    (extract_state : ∀ x, (input x).state = L.sliceState x ∘ extract (L.sliceKey x))
    (k : Fin (Fintype.card L.PublicKey)) :
    let Q := L.publicHistories U metadata route i program input realizes
    let ρ := L.publicDensity (L.publicIndex k)
    Q.sourceDensity k =
      ((↑((ρ.trace.re)⁻¹) : ℂ) •
        ρ.submatrix (extract (L.publicIndex k)) (extract (L.publicIndex k)) :
        Operator (program (L.publicIndex k)).dim) := by
  let Q := L.publicHistories U metadata route i program input realizes
  let ρ := L.publicDensity (L.publicIndex k)
  change Q.sourceDensity k = _
  have hweight : Q.weight k = ρ.trace.re := by
    change (∑ h : {h : Fin (Fintype.card L.Slice) //
      L.publicIndex.symm (L.sliceKey (L.sliceIndex h)) = k}, L.sliceWeight (L.sliceIndex h.val)) =
      ρ.trace.re
    exact ((L.publicFiber k).sum_comp (fun x => L.sliceWeight x.val)).trans
      (L.publicDensity_trace (L.publicIndex k)).symm
  rw [L.publicDensity_reindex]
  let term (x : {x : L.Slice // L.sliceKey x = L.publicIndex k}) :
      Operator (program (L.publicIndex k)).dim :=
    (↑(L.sliceWeight x.val / ρ.trace.re) : ℂ) •
      outer (L.sliceState x.val ∘ extract (L.publicIndex k))
  change _ = ∑ x, term x
  rw [← (L.publicFiber k).sum_comp term]
  unfold PublicHistories.sourceDensity ControlProgram.sourceDensity
  apply Finset.sum_congr rfl
  intro h _
  have hstate : (Q.input k h).state = L.sliceState (L.sliceIndex h.val) ∘
      extract (L.publicIndex k) :=
    input_cast_state program extract (L.publicIndex.symm_apply_eq.mp h.property)
      (input (L.sliceIndex h.val)) _ (extract_state (L.sliceIndex h.val))
  simp only [PublicHistories.conditionalWeight, hweight, hstate]
  rfl

end ClassicalBlocks

def publicTest {P n T M} (J : NativeWireSoundness.Edges P n T M)
    (R : ∀ i, PublicHistories (J.recorded i)) : OpeningTest :=
  OpeningMixture.selectedTest J.slots J.accepted.coherent (fun i => (R i).test)

theorem publicTest_score {P n T M} (J : NativeWireSoundness.Edges P n T M)
    (R : ∀ i, PublicHistories (J.recorded i)) (b : Bool) :
    OpeningMixture.score (publicTest J R) P n b = OpeningMixture.score J.test P n b := by
  rw [publicTest, NativeWireSoundness.Edges.test, OpeningMixture.score_selectedTest,
    OpeningMixture.score_selectedTest]
  simp only [PublicHistories.score]

theorem publicTest_gap {P n T M} (J : NativeWireSoundness.Edges P n T M)
    (R : ∀ i, PublicHistories (J.recorded i)) :
    (publicTest J R).signedGap P n = J.test.signedGap P n := by
  change OpeningMixture.score (publicTest J R) P n false -
    OpeningMixture.score (publicTest J R) P n true =
      OpeningMixture.score J.test P n false - OpeningMixture.score J.test P n true
  rw [publicTest_score, publicTest_score]

end
end OwfCommit.RecordedConflict
