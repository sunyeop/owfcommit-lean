import OwfCommit.Recording.RecordedConflict
import OwfCommit.Simulation.RewindCircuit

/-!
# Projective tests for measured challenge responses

Reading the response in the computational basis and checking it on the wire gives the
acceptance probability of the corresponding projection. The joint test is the first hybrid on
the state accepted for challenge zero.
-/
namespace OwfCommit.ResponseMeasurement

open HamiltonianProtocol Matrix EdgeDephasing RewindCircuit ChallengeSoundness
open scoped ComplexOrder InnerProductSpace
noncomputable section

/-- The challenge response is read from a computational basis register.
    An absent or malformed answer is represented by the empty wire word. -/
structure Layout (d M : ℕ) where
  vertices : Fin d → ℕ
  graph : (j : Fin d) → Graph (vertices j)
  transcript : (j : Fin d) → Commitments (vertices j)
  slot : (j : Fin d) → Fin M → Option (Edge (vertices j))
  word : Fin d → Message

def Layout.flag {d M} (L : Layout d M) (P : BitProtocol) (n : ℕ) (b : Bool) (i : Fin d) : Bool :=
  GraphWire.checkWire P n (L.graph i) (L.transcript i) b (L.word i)

def Layout.full {d M} (L : Layout d M) : FullBasis d M where
  vertices := L.vertices
  graph := L.graph
  commitments := L.transcript
  slot := L.slot
  response j := match GraphWire.decode (L.vertices j) (L.word j) with
    | some (.full answer) => answer
    | _ => ⟨Equiv.refl _, fun _ => []⟩

theorem Layout.full_valid {d M} (L : Layout d M) (P : BitProtocol) (n : ℕ) (i : Fin d)
    (h : L.flag P n false i = true) : L.full.accepted P n i = true := by
  unfold Layout.flag GraphWire.checkWire at h
  cases hd : GraphWire.decode (L.vertices i) (L.word i) with
  | none => simp [hd,check] at h
  | some a =>
    cases a <;> simp_all [Layout.full,FullBasis.accepted,check]

private theorem proj_sq {d} (p : Fin d → Bool) : selectionProjector p * selectionProjector p = selectionProjector p := by
  rw [selectionProjector, diagonal_mul_diagonal]
  congr 1
  funext i
  cases p i <;> simp

private theorem proj_star {d} (p : Fin d → Bool) : (selectionProjector p)ᴴ = selectionProjector p := by
  rw [selectionProjector,diagonal_conjTranspose]
  congr 1
  funext i
  cases hp : p i <;> simp [hp]

private theorem proj_pos {d} (p : Fin d → Bool) : (selectionProjector p).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self (selectionProjector p)
  simpa only [proj_star,proj_sq] using h

private theorem proj_complement {d} (p : Fin d → Bool) : (1-selectionProjector p).PosSemidef := by
  have he : 1 - selectionProjector p = selectionProjector (fun i => !p i) := by
    ext i j : 1
    by_cases hij : i = j
    · subst j
      cases hp : p i <;> simp [selectionProjector,hp]
    · simp [selectionProjector, hij]
  exact he ▸ proj_pos _

structure Round (P : BitProtocol) (n d M : ℕ) where
  layout : Bool → Layout d M
  density : Operator d
  positive : density.PosSemidef
  normalized : density.trace = 1
  /-- In the full-answer coordinates, this undoes the first response
      and then computes the second. -/
  rotation : unitaryGroup (Fin d) ℂ
  classicalTranscript : ∀ e i j, (layout false).full.labels.transcript e i ≠
    (layout false).full.labels.transcript e j → density i j = 0
  classicalPresence : ∀ e i j, (layout false).full.labels.present e i ≠
    (layout false).full.labels.present e j → density i j = 0
  preservesTranscript : ∀ e i j, rotation.val i j ≠ 0 →
    (layout true).full.labels.transcript e i = (layout false).full.labels.transcript e j

namespace Round
variable {P n d M} (A : Round P n d M)

def projector : Bool → Operator d
  | false => selectionProjector ((A.layout false).flag P n false)
  | true => A.rotation.valᴴ * selectionProjector ((A.layout true).flag P n true) * A.rotation.val

theorem projector_star (b : Bool) : (A.projector b)ᴴ = A.projector b := by
  cases b
  · exact proj_star _
  · simp only [projector,conjTranspose_mul,conjTranspose_conjTranspose,proj_star,Matrix.mul_assoc]

theorem projector_sq (b : Bool) : A.projector b * A.projector b = A.projector b := by
  cases b
  · exact proj_sq _
  · let U := A.rotation.val
    let Q := selectionProjector ((A.layout true).flag P n true)
    have hU : U * Uᴴ = 1 := Unitary.coe_mul_star_self A.rotation
    change (Uᴴ * Q * U) * (Uᴴ * Q * U) = Uᴴ * Q * U
    calc
      _ = Uᴴ * (Q * (U * Uᴴ) * Q) * U := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU,Matrix.mul_one,proj_sq]

private def lifted (b : Bool) := clm (extend d (A.projector b))

private theorem projective (b : Bool) : IsStarProjection (A.lifted b) where
  isIdempotentElem := by
    change (A.lifted b).comp (A.lifted b) = A.lifted b
    rw [lifted, ← clm_mul, ← extend_mul, A.projector_sq]
  isSelfAdjoint := by
    change (A.lifted b).adjoint = A.lifted b
    rw [lifted, ← clm_adjoint, ← extend_adjoint, A.projector_star]

private theorem range_eq (b : Bool) : (A.lifted b).range.starProjection = A.lifted b := by
  obtain ⟨_,h⟩ := isStarProjection_iff_eq_starProjection_range.mp (A.projective b)
  exact h.symm

def tests : Tests where
  dim := d*d
  ψ := purify A.density A.positive
  unit := purify_norm _ _ A.normalized
  test b := (A.lifted b).range

theorem accept (b : Bool) : A.tests.accept b = (A.projector b * A.density).trace.re := by
  change ‖(A.lifted b).range.starProjection (purify A.density A.positive)‖ ^ 2 = _
  rw [A.range_eq, lifted, norm_purified_action, trace_mul_cycle, A.projector_star, A.projector_sq]

def outputState : Bool → Operator d
  | false => A.density
  | true => A.rotation.val * A.density * A.rotation.valᴴ

theorem outputState_pos (b : Bool) : (A.outputState b).PosSemidef := by
  cases b
  · exact A.positive
  · exact A.positive.mul_mul_conjTranspose_same A.rotation.val

theorem outputState_trace (b : Bool) : (A.outputState b).trace = 1 := by
  cases b
  · exact A.normalized
  · have hu : A.rotation.valᴴ * A.rotation.val = 1 := Unitary.coe_star_mul_self A.rotation
    rw [outputState,trace_mul_cycle,hu,one_mul,A.normalized]

private theorem diag_nonneg (b : Bool) (j : Fin d) : 0 ≤ (A.outputState b j j).re :=
  (Complex.nonneg_iff.mp (A.outputState_pos b).diag_nonneg).1

/-- Measure the actual response basis, then run the public wire verifier. -/
def outcome (b : Bool) : PMF (Fin d) :=
  PMF.ofFintype (fun j => ENNReal.ofReal (A.outputState b j j).re) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => A.diag_nonneg b j)]
    have ht := congrArg Complex.re (A.outputState_trace b)
    simpa only [trace, diag, Complex.re_sum,Complex.one_re,ENNReal.ofReal_one] using
      congrArg ENNReal.ofReal ht)

def law (b : Bool) : PMF Bool := (A.outcome b).map ((A.layout b).flag P n b)

theorem accept_law (b : Bool) : A.tests.accept b = (A.law b true).toReal := by
  let p := (A.layout b).flag P n b
  have htrace : (A.projector b * A.density).trace =
      (selectionProjector p * A.outputState b).trace := by
    cases b
    · rfl
    · change ((A.rotation.valᴴ * selectionProjector _ * A.rotation.val) * A.density).trace =
        (selectionProjector _ * (A.rotation.val * A.density * A.rotation.valᴴ)).trace
      simpa only [Matrix.mul_assoc] using trace_mul_comm A.rotation.valᴴ
        (selectionProjector ((A.layout true).flag P n true) * A.rotation.val * A.density)
  rw [A.accept, htrace, law, PMF.map_apply,tsum_fintype,ENNReal.toReal_sum]
  · simp only [selectionProjector,trace,diag,Complex.re_sum,Matrix.diagonal_mul]
    apply Finset.sum_congr rfl
    intro j _
    have hv : A.outcome b j = ENNReal.ofReal (A.outputState b j j).re := rfl
    rw [hv]
    cases hp : (A.layout b).flag P n b j <;> simp [p,hp,ENNReal.toReal_ofReal (A.diag_nonneg b j)]
  · intro j _
    split
    · exact (A.outcome b).apply_ne_top j
    · simp

theorem joint : A.tests.joint =
    (A.projector true * selection ((A.layout false).flag P n false) A.density).trace.re := by
  change ‖(A.lifted true).range.starProjection
    ((A.lifted false).range.starProjection (purify A.density A.positive))‖ ^ 2 = _
  rw [A.range_eq, A.range_eq]
  change ‖((A.lifted true).comp (A.lifted false)) (purify A.density A.positive)‖ ^ 2 = _
  rw [lifted,lifted, ← clm_mul, ← extend_mul, norm_purified_action, selection_eq_conjugation]
  change (((A.projector true * A.projector false) * A.density *
    (A.projector true * A.projector false)ᴴ).trace).re =
      ((A.projector true * (A.projector false * A.density * (A.projector false)ᴴ)).trace).re
  rw [conjTranspose_mul]
  let Q := A.projector true
  let B := A.projector false * A.density * (A.projector false)ᴴ
  have h : ((Q * B) * Qᴴ).trace = (Q * B).trace := by
    rw [trace_mul_cycle]
    change ((A.projector true)ᴴ * A.projector true * B).trace = _
    rw [A.projector_star,A.projector_sq]
  simpa only [Q,B,Matrix.mul_assoc] using congrArg Complex.re h

private theorem classicalEffect (e : Fin M) (i j : Fin d) (hne :
    (A.layout false).full.labels.transcript e i ≠ (A.layout false).full.labels.transcript e j) :
    A.projector true i j = 0 := by
  simp only [projector,selectionProjector]
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  rw [Matrix.mul_diagonal,Matrix.conjTranspose_apply]
  by_cases hi : A.rotation.val k i = 0
  · simp [hi]
  by_cases hj : A.rotation.val k j = 0
  · simp [hj]
  exact (hne ((A.preservesTranscript e k i hi).symm.trans (A.preservesTranscript e k j hj))).elim

/-- Project on the actual wire acceptance flag; keep the probability of
    reaching this state in its trace. -/
def accepted : AcceptedData P n d M := by
  let L := A.layout false
  let p := L.flag P n false
  let U := A.rotation.val
  let Q := selectionProjector ((A.layout true).flag P n true)
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self A.rotation
  have hcomp : 1 - Uᴴ * Q * U = Uᴴ * (1-Q) * U := by
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,hu]
  refine AcceptedData.ofGraph L.full (selection p A.density) (A.projector true)
    (selection_pos p A.positive) ((selection_trace_le p A.positive).trans (by simp [A.normalized]))
    ((proj_pos _).conjTranspose_mul_mul_same U) (by
      change (1-Uᴴ*Q*U).PosSemidef
      rw [hcomp]
      exact (proj_complement _).conjTranspose_mul_mul_same U) ?_ A.classicalEffect ?_ ?_
  · intro e i j hij
    simp [selection, A.classicalTranscript e i j hij]
  · intro e i j hij
    simp [selection, A.classicalPresence e i j hij]
  · intro i j hij
    have h : p i = true ∧ p j = true := by
      cases hi : p i <;> cases hj : p j <;> simp_all [selection]
    exact ⟨L.full_valid P n i h.1,L.full_valid P n j h.2⟩

theorem first : A.accepted.hybrid 0 = A.tests.joint := A.joint.symm

end Round
end
end OwfCommit.ResponseMeasurement
