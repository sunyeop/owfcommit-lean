import OwfCommit.Arguments.Soundness.EdgeDephasing
import OwfCommit.Opening.OpeningMixture

/-! A finite string opening test. Verify all coordinates before dephasing
any message bit, and retain the unconditional weight of the accepted branch.
This is a matrix identity for a given test, with no computational hypotheses. -/

namespace OwfCommit.StringOpening

open Matrix EdgeDephasing
open scoped Classical ComplexOrder
noncomputable section

variable {m : ℕ}

/-- The string verifier checks every local bit opening. -/
def verify (P : BitProtocol) (n : ℕ) (t : Fin m → Transcript)
    (b : Bits m) (w : Fin m → Message) : Bool :=
  decide (∀ i, P.verify n (t i) (b i) (w i) = true)

/-- Each vector opens correctly for every choice of the local random tapes. -/
theorem perfect {P : BitProtocol} (correct : PerfectlyCorrect P) (n : ℕ) (b : Bits m)
    (s : Fin m → Bits (P.senderCoins n)) (r : Fin m → Bits (P.receiverCoins n)) :
    let t := fun i => P.honestTranscript n (b i) (s i) (r i)
    verify P n t b (fun i => P.openBit n (b i) (s i) (t i)) = true :=
  decide_eq_true (fun i => correct n (b i) (s i) (r i))

/-- All coordinates share one joint state and one continuation effect.
Only the transcript labels must already be classical. -/
structure Test (m : ℕ) where
  dim : ℕ
  transcript : Fin m → Fin dim → Transcript
  bit : Fin m → Fin dim → Bool
  witness : Fin m → Fin dim → Message
  state : Operator dim
  effect : Operator dim
  state_pos : state.PosSemidef
  trace_le_one : state.trace.re ≤ 1
  effect_pos : effect.PosSemidef
  effect_le_one : (1 - effect).PosSemidef
  classical_state : ∀ i a b, transcript i a ≠ transcript i b → state a b = 0
  classical_effect : ∀ i a b, transcript i a ≠ transcript i b → effect a b = 0

namespace Test

variable (T : Test m) (P : BitProtocol) (n : ℕ) {p : ℕ}

def message (a : Fin T.dim) : Bits m := fun i => T.bit i a

def valid (a : Fin T.dim) : Bool :=
  verify P n (fun i => T.transcript i a) (T.message a) (fun i => T.witness i a)

/-- Apply the full verifier's acceptance projector on both sides. -/
def accepted : Operator T.dim := selection (T.valid P n) T.state

/-- The unnormalized state after verification. Measuring the message
erases entries between distinct strings and preserves coherence between
witnesses for the same string. -/
def challengeState (measure : Bool) : Operator T.dim :=
  if measure then
    fun a b => if T.message a = T.message b then T.accepted P n a b else 0
  else T.accepted P n

/-- Continuation acceptance without message measurement minus acceptance
with measurement. Rejected openings contribute zero to both terms. -/
def signedGap : ℝ :=
  (T.effect * T.challengeState P n false).trace.re -
  (T.effect * T.challengeState P n true).trace.re

def labels (p : ℕ) : Labels T.dim p where
  present i _ := decide (i.val < m)
  transcript i := if h : i.val < m then T.transcript ⟨i.val,h⟩ else fun _ => []
  bit i := if h : i.val < m then T.bit ⟨i.val,h⟩ else fun _ => false
  witness i := if h : i.val < m then T.witness ⟨i.val,h⟩ else fun _ => []

theorem valid_at {a : Fin T.dim} (v : T.valid P n a = true) (i : Fin m) :
    P.verify n (T.transcript i a) (T.bit i a) (T.witness i a) = true :=
  (of_decide_eq_true v) i

/-- Every nonzero entry of the accepted state has valid openings on both
sides at every real coordinate, even for entangled openings. -/
def data (p : ℕ) : AcceptedData P n T.dim p where
  labels := T.labels p
  state := T.accepted P n
  statePos := selection_pos _ T.state_pos
  traceLeOne := (selection_trace_le _ T.state_pos).trans T.trace_le_one
  effect := T.effect
  effectPos := T.effect_pos
  effectLeOne := T.effect_le_one
  classicalState i a b ne := by
    by_cases hi : i.val < m
    · have diff : T.transcript ⟨i.val,hi⟩ a ≠ T.transcript ⟨i.val,hi⟩ b := by
        simpa [labels,hi] using ne
      simp [accepted,selection,T.classical_state _ _ _ diff]
    · simp [labels,hi] at ne
  classicalEffect i a b ne := by
    by_cases hi : i.val < m
    · exact T.classical_effect ⟨i.val,hi⟩ a b (by simpa [labels,hi] using ne)
    · simp [labels,hi] at ne
  classicalPresence _ _ _ ne := (ne rfl).elim
  verified i a b nonzero present _ := by
    have hi : i.val < m := of_decide_eq_true present
    have ok : (T.valid P n a && T.valid P n b) = true := by
      by_contra bad
      exact nonzero (ite_eq_right bad)
    simp only [Bool.and_eq_true] at ok
    obtain ⟨va,vb⟩ := ok
    simpa [labels,hi] using And.intro
      (T.valid_at P n va ⟨i.val,hi⟩) (T.valid_at P n vb ⟨i.val,hi⟩)

def selected (_h : m ≤ p) (i : Fin p) : OpeningTest :=
  (T.data P n p).coherent i

/-- A real position exposes its own bit and witness after dephasing only the
preceding bits of the already verified string. -/
theorem real_position (h : m ≤ p) (i : Fin m) :
    let S := T.selected P n h (Fin.castLE h i)
    S.transcript = T.transcript i ∧ S.bit = T.bit i ∧ S.witness = T.witness i ∧
    S.state = (T.data P n p).hybridState i.val ∧ S.effect = T.effect := by
  simp [selected,AcceptedData.coherent,data,labels,i.isLt]
  constructor
  · funext a
    simp [Labels.measuredBit,i.isLt]
  · ext a b : 1
    simp [selection]

theorem padding (h : m ≤ p) (i : Fin p) (hi : m ≤ i.val) :
    (T.selected P n h i).state = 0 := by
  ext a b : 1
  simp [selected,AcceptedData.coherent,selection,data,labels,Nat.not_lt.mpr hi]

theorem padding_gap (h : m ≤ p) (i : Fin p) (hi : m ≤ i.val) :
    (T.selected P n h i).signedGap P n = 0 := by
  have zero (b : Bool) : (T.selected P n h i).challengeState P n b = 0 := by
    ext x y : 1
    simp [OpeningTest.challengeState,T.padding P n h i hi]
  simp [OpeningTest.signedGap,zero]

def Agrees (k : ℕ) (a b : Fin T.dim) : Prop :=
  ∀ i : Fin m, i.val < k → T.bit i a = T.bit i b

private theorem step_real (h : m ≤ p) (i : Fin m) :
    (T.data P n p).stepLabel i.val = T.bit i := by
  funext a
  have hp := Nat.lt_of_lt_of_le i.isLt h
  simp [AcceptedData.stepLabel,Labels.measuredBit,data,labels,hp,i.isLt]

private theorem step_padding (p k : ℕ) (hk : m ≤ k) :
    (T.data P n p).stepLabel k = fun _ => false := by
  funext a
  by_cases hp : k < p <;>
    simp [AcceptedData.stepLabel,Labels.measuredBit,data,labels,hp,Nat.not_lt.mpr hk]

private theorem agrees_succ (h : m ≤ p) (k : ℕ) (a b : Fin T.dim) :
    T.Agrees (k+1) a b ↔ T.Agrees k a b ∧
      (T.data P n p).stepLabel k a = (T.data P n p).stepLabel k b := by
  constructor
  · intro eq
    refine ⟨fun i hi => eq i (by omega),?_⟩
    by_cases hk : k < m
    · have real : (T.data P n p).stepLabel k = T.bit ⟨k,hk⟩ := T.step_real P n h ⟨k,hk⟩
      rw [real]
      exact eq ⟨k,hk⟩ (by simp)
    · rw [T.step_padding P n p k (by omega)]
  · rintro ⟨prev,now⟩ i hi
    by_cases old : i.val < k
    · exact prev i old
    · have e : k = i.val := by omega
      rw [e,T.step_real P n h i] at now
      exact now

/-- Prefix measurement preserves the accepted matrix entries with equal
measured bits and zeros all others. Witnesses are unrestricted. -/
theorem prefix_entry (h : m ≤ p) (k : ℕ) (a b : Fin T.dim) :
    (T.data P n p).hybridState k a b =
      if T.Agrees k a b then T.accepted P n a b else 0 := by
  induction k with
  | zero => simp [AcceptedData.hybridState,data,Agrees]
  | succ k ih =>
    rw [AcceptedData.hybridState]
    simp only [XorHybrid.dephase,ih,T.agrees_succ P n h]
    by_cases hstep : (T.data P n p).stepLabel k a = (T.data P n p).stepLabel k b <;> simp [hstep]

theorem full_state (h : m ≤ p) :
    (T.data P n p).hybridState p = T.challengeState P n true := by
  ext a b : 1
  have eq : T.Agrees p a b ↔ T.message a = T.message b := by
    exact ⟨fun same => funext fun i => same i (Nat.lt_of_lt_of_le i.isLt h),
      fun same i _ => congrFun same i⟩
  rw [T.prefix_entry P n h]
  simp [challengeState,eq]

theorem challengeState_pos (b : Bool) : (T.challengeState P n b).PosSemidef := by
  cases b
  · exact selection_pos _ T.state_pos
  · rw [← T.full_state P n (le_refl m)]
    exact (T.data P n m).hybridState_pos m

theorem challengeState_trace (b : Bool) :
    (T.challengeState P n b).trace = (T.accepted P n).trace := by
  cases b
  · rfl
  · rw [← T.full_state P n (le_refl m)]
    exact (T.data P n m).hybridState_trace m

private theorem telescope {A : Type} [AddCommGroup A] (f : ℕ → A) (p : ℕ) :
    (∑ i : Fin p, (f i.val - f (i.val+1))) = f 0 - f p := by
  rw [Fin.sum_univ_eq_sum_range (fun i => f i - f (i+1))]
  simpa only [neg_sub_neg] using Finset.sum_range_sub (fun i => -f i) p

/-- The selected challenge differences sum to the entire string challenge
difference, entry by entry, before applying the continuation effect. -/
theorem matrix_sum (h : m ≤ p) :
    (∑ i : Fin p, ((T.selected P n h i).challengeState P n false -
      (T.selected P n h i).challengeState P n true : Operator T.dim)) =
    T.challengeState P n false - T.challengeState P n true := by
  let D := T.data P n p
  calc
    _ = ∑ i : Fin p, (D.hybridState i.val - D.hybridState (i.val+1)) :=
      Finset.sum_congr rfl (fun i _ => D.coherentDelta i)
    _ = D.hybridState 0 - D.hybridState p := telescope D.hybridState p
    _ = _ := by rw [← T.full_state P n h]; rfl

/-- Sum the signed changes from measuring one more coordinate at a time.
Padding contributes zero, so the sum is the full string gap before taking
any absolute values. -/
theorem sum_selected (h : m ≤ p) :
    (∑ i : Fin p, (T.selected P n h i).signedGap P n) = T.signedGap P n := by
  let D := T.data P n p
  calc
    _ = ∑ i : Fin p, (D.hybrid i.val - D.hybrid (i.val+1)) :=
      Finset.sum_congr rfl (fun i _ => D.coherentGap i)
    _ = D.hybrid 0 - D.hybrid p := telescope D.hybrid p
    _ = _ := by unfold signedGap; rw [← T.full_state P n h]; rfl

@[simp] theorem empty_gap (S : Test 0) : S.signedGap P n = 0 := by
  simpa using (S.sum_selected P n (le_refl 0)).symm

/-- Classical uniform mixing over all positions, including padding. -/
def sample (h : m ≤ p) (hp : 0 < p) : OpeningTest :=
  OpeningMixture.mix (T.selected P n h) (fun _ => (p : ℝ)⁻¹)
    (fun _ => by positivity) (by
      have nz : (p : ℝ) ≠ 0 := by positivity
      simp [nsmul_eq_mul,nz])

/-- The average uses the unnormalized acceptance weights. Rejected openings
and padded positions contribute zero. -/
theorem average (h : m ≤ p) (hp : 0 < p) :
    (T.sample P n h hp).signedGap P n = (p : ℝ)⁻¹ * T.signedGap P n := by
  change OpeningMixture.score (T.sample P n h hp) P n false -
    OpeningMixture.score (T.sample P n h hp) P n true = _
  unfold sample
  rw [OpeningMixture.score_mix, OpeningMixture.score_mix, ← Finset.sum_sub_distrib]
  simp only [← mul_sub, ← Finset.mul_sum]
  exact congrArg (fun z => (p : ℝ)⁻¹ * z) (T.sum_selected P n h)

end Test
end
end OwfCommit.StringOpening
