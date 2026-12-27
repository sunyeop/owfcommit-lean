import OwfCommit.Model.ClassicalInteraction

/-! An unbounded classical receiver can sample the public replies of a
finite-dimensional receiver on every reachable transcript. Its transition
table depends on the transcript and the next sender message, with the same
table for both committed bits. -/

namespace OwfCommit.ClassicalInteraction

open Matrix
open scoped BigOperators ComplexOrder ENNReal

/-- A classical response distribution for each history and incoming message, with an
explicit abort outcome. -/
structure ReplyPolicy (messages : Finset Message) where
  transition : Transcript → Message → Option (↥messages) → ℝ
  nonneg : ∀ t m r, 0 ≤ transition t m r
  total : ∀ t m, ∑ r, transition t m r = 1

def ReplyPolicy.likelihood {messages : Finset Message} (Q : ReplyPolicy messages) :
    (k : ℕ) → Transcript → PublicTrace (↥messages) k → ℝ
  | 0, _, _ => 1
  | _ + 1, t, (m, none) => Q.transition t m none
  | k + 1, t, (m, some (r, rest)) =>
    Q.transition t m (some r) * Q.likelihood k (t ++ [(m, r.val)]) rest

private noncomputable def priorRev (R : QuantumReceiver) :
    Transcript → JointOperator R.privateDim R.referenceDim
  | [] => R.initial
  | (m, r) :: rev =>
    if hr : r ∈ R.messages then
      (R.step rev.reverse m).branch (some ⟨r, hr⟩) (priorRev R rev)
    else 0

private theorem priorRev_pos (R : QuantumReceiver) (rev : Transcript) :
    (priorRev R rev).PosSemidef := by
  induction rev with
  | nil => exact R.initial_pos
  | cons mr rev ih =>
    obtain ⟨m,r⟩ := mr
    unfold priorRev
    split
    · exact Instrument.branch_pos _ _ ih
    · exact Matrix.PosSemidef.zero

noncomputable def QuantumReceiver.prior (R : QuantumReceiver) (t : Transcript) :=
  priorRev R t.reverse

private theorem prior_snoc (R : QuantumReceiver) (t : Transcript) (m : Message) (r : R.Reply) :
    R.prior (t ++ [(m, r.val)]) = (R.step t m).branch (some r) (R.prior t) := by
  simp [QuantumReceiver.prior, priorRev, r.property]

private theorem branchMass_total (R : QuantumReceiver) (t : Transcript) (m : Message) :
    (∑ o, ((R.step t m).branch o (R.prior t)).trace.re) = (R.prior t).trace.re := by
  simpa only [Complex.re_sum] using
    congrArg Complex.re ((R.step t m).sum_branch_trace (R.prior t))

private theorem branchMass_nonneg (R : QuantumReceiver) (t : Transcript) (m : Message)
    (o : Option R.Reply) : 0 ≤ ((R.step t m).branch o (R.prior t)).trace.re :=
  (Complex.nonneg_iff.mp ((R.step t m).branch_pos o (priorRev_pos R t.reverse)).trace_nonneg).1

/-- Normalizing the receiver's branch weights produces a classical response
    distribution. On zero-mass transcripts it is harmless to abort. -/
noncomputable def QuantumReceiver.toPolicy (R : QuantumReceiver) : ReplyPolicy R.messages where
  transition t m o := if (R.prior t).trace.re = 0 then (if o = none then 1 else 0)
    else ((R.step t m).branch o (R.prior t)).trace.re / (R.prior t).trace.re
  nonneg t m o := by
    split
    · split <;> norm_num
    · exact div_nonneg (branchMass_nonneg R t m o)
        (Complex.nonneg_iff.mp (priorRev_pos R t.reverse).trace_nonneg).1
  total t m := by
    by_cases h : (R.prior t).trace.re = 0
    · simp [h]
    · simp only [h, ↓reduceIte, ← Finset.sum_div, branchMass_total, div_self h]

private theorem transition_mass (R : QuantumReceiver) (t : Transcript) (m : Message)
    (o : Option R.Reply) : (R.prior t).trace.re * R.toPolicy.transition t m o =
        ((R.step t m).branch o (R.prior t)).trace.re := by
  by_cases h : (R.prior t).trace.re = 0
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => branchMass_nonneg R t m i).mp
      ((branchMass_total R t m).trans h) o (Finset.mem_univ o)
    simp [h, hz]
  · simp only [QuantumReceiver.toPolicy, h, ↓reduceIte]
    field_simp

/-- The mass of each continuation equals its classical likelihood times the initial branch
mass, including at zero-mass histories. -/
theorem runBranch_trace_eq_likelihood (R : QuantumReceiver) (k : ℕ) (t : Transcript)
    (u : PublicTrace R.Reply k) : (R.runBranch k t u (R.prior t)).trace.re =
      (R.prior t).trace.re * R.toPolicy.likelihood k t u := by
  induction k generalizing t with
  | zero => cases u; simp [QuantumReceiver.runBranch, ReplyPolicy.likelihood]
  | succ k ih =>
    change Message × Option (R.Reply × PublicTrace R.Reply k) at u
    rcases u with ⟨m, _ | ⟨r, rest⟩⟩
    · exact (transition_mass R t m none).symm
    · simp only [QuantumReceiver.runBranch, ReplyPolicy.likelihood, ← prior_snoc, ih, ← mul_assoc]
      rw [transition_mass, prior_snoc]

noncomputable def transcriptMass (P : BitProtocol) (n : ℕ) (messages : Finset Message)
    (Q : ReplyPolicy messages) (b : Bool) (u : PublicTrace (↥messages) (P.rounds n)) : ℝ := by
  classical
  exact ((Fintype.card (Bits (P.senderCoins n)) : ℝ)⁻¹ *
      ∑ s, if followsMessages P messages n b s (P.rounds n) [] u then (1 : ℝ) else 0) *
    Q.likelihood (P.rounds n) [] u

/-- Classical statistical distance on finite sets of complete transcripts.
    All possible transcripts are obtained from the finite sender tapes and
    reply paths. Taking the whole reachable support gives the usual distance. -/
def ClassicalTranscriptBound (P : BitProtocol) (n : ℕ) (ε : ℝ≥0∞) : Prop :=
  ∀ (messages : Finset Message) (Q : ReplyPolicy messages)
    (U : Finset (PublicTrace (↥messages) (P.rounds n))),
      ENNReal.ofReal ((∑ u : ↥U, |transcriptMass P n messages Q false u.val -
        transcriptMass P n messages Q true u.val|) / 2) ≤ ε

/-- A bound uniform over the classical policies and finite trace sets also bounds the joint
view of every quantum receiver and its reference. -/
theorem quantumView_le_of_classical (P : BitProtocol) (n : ℕ) {ε : ℝ≥0∞}
    (classicalBound : ClassicalTranscriptBound P n ε) (R : QuantumReceiver) :
    (views P n R).traceDistance ≤ ε := by
  have massEq (b : Bool) (u : Label P n R) :
      probability P R n b u = transcriptMass P n R.messages R.toPolicy b u.val := by
    have h := runBranch_trace_eq_likelihood R (P.rounds n) [] u.val
    simp only [QuantumReceiver.prior, List.reverse_nil, priorRev, R.initial_trace,
      Complex.one_re, one_mul] at h
    rw [probability_eq_weight_trace, h]
    rfl
  rw [traceDistance_views]
  simp only [massEq]
  exact classicalBound R.messages R.toPolicy (terminalLabels P n R)

end OwfCommit.ClassicalInteraction
