import OwfCommit.Opening.OpeningMeasurement
import OwfCommit.Model.ClassicalMessageTheorem
import OwfCommit.Binding.PolicyRealization

/-! The raw sender interface accepts opening tests without a circuit or
reachability condition. A single common transcript can therefore be used
coherently in that interface. -/
namespace OwfCommit.BindingModelAdequacy

open Filter Matrix ClassicalInteraction
open scoped Classical ComplexOrder ENNReal Topology
noncomputable section

def OppositeOpenings (P : BitProtocol) (n : ℕ) : Prop :=
  ∃ t w₀ w₁, P.verify n t false w₀ = true ∧ P.verify n t true w₁ = true

private def plus : Operator 2 := fun _ _ => 1/2

private theorem plus_pos : plus.PosSemidef := by
  have eq : plus = (1/2 : ℝ) • vecMulVec (fun _ : Fin 2 => (1 : ℂ)) (star (fun _ => 1)) := by
    ext i j : 1
    norm_num [plus, Matrix.smul_apply, vecMulVec, Complex.real_smul]
  rw [eq]
  exact (posSemidef_vecMulVec_self_star (fun _ : Fin 2 => (1 : ℂ))).smul
    (show (0 : ℝ) ≤ 1/2 by norm_num)

private theorem one_sub_plus_pos : (1 - plus).PosSemidef := by
  let v : Fin 2 → ℂ := fun i => if i = 0 then 1 else -1
  have eq : 1 - plus = (1/2 : ℝ) • vecMulVec v (star v) := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      norm_num [plus, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, vecMulVec, v,
        Complex.real_smul]
  rw [eq]
  exact (posSemidef_vecMulVec_self_star v).smul (by norm_num)

/-- Prepare the coherent superposition of the two specified opening labels
and test its projection onto the original state. This is an `OpeningTest`
record in the raw semantics. -/
abbrev coherent (t : Transcript) (w₀ w₁ : Message) : OpeningTest where
  dim := 2
  transcript _ := t
  bit i := i == 1
  witness i := if i = 1 then w₁ else w₀
  state := plus
  effect := plus
  state_pos := plus_pos
  trace_le_one := by norm_num [plus, Matrix.trace, Fin.sum_univ_two]
  effect_pos := plus_pos
  effect_le_one := one_sub_plus_pos
  classical_state _ _ h := (h rfl).elim
  classical_effect _ _ h := (h rfl).elim

theorem coherent_gap (P : BitProtocol) (n : ℕ) (t : Transcript) (w₀ w₁ : Message)
    (h₀ : P.verify n t false w₀ = true) (h₁ : P.verify n t true w₁ = true) :
    (coherent t w₀ w₁).signedGap P n = 1/2 := by
  rw [OpeningTest.signedGap_eq_trace_validCrossBitTerms]
  have accepted (i : Fin 2) : P.verify n t (i == 1) (if i = 1 then w₁ else w₀) = true := by
    by_cases eq : i = 1
    · simpa only [eq, beq_self_eq_true, ite_true] using h₁
    · have bit : (i == 1) = false := by
        have ne : (i == 1) ≠ true := fun h => eq (beq_iff_eq.mp h)
        exact Bool.eq_false_of_not_eq_true ne
      simpa only [bit, ite_eq_right eq] using h₀
  have distinct : Function.Injective (fun i : Fin 2 => i == 1) := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  let cross : Operator 2 := fun i j => if i = j then 0 else (1/2 : ℂ)
  have crossEq : (coherent t w₀ w₁).validCrossBitTerms P n = cross := by
    ext i j : 1
    change (if P.verify n t (i == 1) (if i = 1 then w₁ else w₀) = true ∧
      P.verify n t (j == 1) (if j = 1 then w₁ else w₀) = true ∧
      (i == 1) ≠ (j == 1) then (1/2 : ℂ) else 0) = cross i j
    simp only [accepted, true_and]
    by_cases eq : i = j
    · subst j
      simp [cross]
    · have bitNe : (i == 1) ≠ (j == 1) := fun h => eq (distinct h)
      exact (ite_eq_left bitNe).trans (ite_eq_right eq).symm
  rw [crossEq]
  change (plus * cross).trace.re = _
  rw [Matrix.trace, Fin.sum_univ_two]
  change ((plus * cross) 0 0 + (plus * cross) 1 1).re = _
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  norm_num [plus, cross, Complex.div_re, Complex.mul_re]

theorem exists_test_gap_half {P : BitProtocol} {n : ℕ} (h : OppositeOpenings P n) :
    ∃ T : OpeningTest, T.signedGap P n = 1/2 := by
  obtain ⟨t,w₀,w₁,h₀,h₁⟩ := h
  exact ⟨coherent t w₀ w₁,coherent_gap P n t w₀ w₁ h₀ h₁⟩

/-- This interpretation retains the operational quantum receiver and admits
every family of per-length opening tests. -/
def allTests : SenderSemantics where
  uniformClassicalP _ := True
  Attack := ℕ → OpeningTest
  openingTest _ tests n := tests n

theorem not_collapseBinding {P : BitProtocol} (overlap : ∃ᶠ n in atTop, OppositeOpenings P n) :
    ¬ CollapseBinding allTests.execution P := by
  intro binding
  let tests (n : ℕ) : OpeningTest := if h : OppositeOpenings P n then
    Classical.choose (exists_test_gap_half h) else coherent [] [] []
  have small := binding tests
  have lim : Tendsto (fun n => ENNReal.ofReal |(tests n).signedGap P n|) atTop (𝓝 0) := by
    simpa [CollapseBinding, SenderSemantics.execution, allTests] using small 0
  have ht : (0 : ℝ≥0∞) < ENNReal.ofReal (1/2 : ℝ) := ENNReal.ofReal_pos.mpr (by norm_num)
  obtain ⟨n, hn, hsmall⟩ := (overlap.and_eventually (lim.eventually_lt_const ht)).exists
  have testGap : (tests n).signedGap P n = 1/2 := by
    simpa only [tests, dite_eq_left hn] using Classical.choose_spec (exists_test_gap_half hn)
  rw [testGap, abs_of_nonneg (by norm_num)] at hsmall
  exact (lt_irrefl _) hsmall

private def fixedChoice (messages : Finset Message) (reply : Transcript → Message → Message)
    (t : Transcript) (m : Message) : Option (↥messages) :=
  if h : reply t m ∈ messages then some ⟨reply t m,h⟩ else none

private def fixedPolicy (messages : Finset Message) (reply : Transcript → Message → Message) :
    ReplyPolicy messages where
  transition t m o := if o = fixedChoice messages reply t m then 1 else 0
  nonneg _ _ _ := by split <;> norm_num
  total _ _ := by simp

private def step (send : Transcript → Message) (reply : Transcript → Message → Message)
    (t : Transcript) : Transcript := t ++ [(send t, reply t (send t))]

private theorem iterate_preserves (send : Transcript → Message) (reply : Transcript → Message → Message)
    (k : ℕ) (t : Transcript) (packet : Message × Message) (h : packet ∈ t) :
    packet ∈ ((step send reply)^[k]) t := by
  induction k generalizing t with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (List.mem_append_left _ h)

private def completed {messages : Finset Message} :
    (k : ℕ) → Transcript → PublicTrace (↥messages) k → Option Transcript
  | 0, t, _ => some t
  | _+1, _, (_, none) => none
  | k+1, t, (m, some (r,u)) => completed k (t ++ [(m,r.val)]) u

/-- Positive paths with a fixed honest reply tape deliver its honest
transcript if the receiver alphabet contains every reply on that transcript. -/
private theorem follows_fixed {P : BitProtocol} {n : ℕ} {b : Bool} (s : Bits (P.senderCoins n))
    (r : Bits (P.receiverCoins n)) (messages : Finset Message) (k : ℕ) (t : Transcript)
    (u : PublicTrace (↥messages) k) (follows : followsMessages P messages n b s k t u)
    (live : (fixedPolicy messages (P.reply n r)).likelihood k t u ≠ 0)
    (covered : ∀ p ∈ ((step (P.send n b s) (P.reply n r))^[k]) t, p.2 ∈ messages) :
    completed k t u = some (((step (P.send n b s) (P.reply n r))^[k]) t) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply] at covered ⊢
    let packet := (P.send n b s t, P.reply n r t (P.send n b s t))
    have enters : packet ∈ step (P.send n b s) (P.reply n r) t := by simp [step,packet]
    have mem : P.reply n r t (P.send n b s t) ∈ messages :=
      covered packet (iterate_preserves (P.send n b s) (P.reply n r) k _ packet enters)
    have choice : fixedChoice messages (P.reply n r) t (P.send n b s t) =
        some ⟨P.reply n r t (P.send n b s t),mem⟩ := by simp [fixedChoice,mem]
    change Message × Option (↥messages × PublicTrace (↥messages) k) at u
    rcases u with ⟨m, _ | ⟨a,rest⟩⟩
    · change P.send n b s t = m at follows
      subst m
      simp [ReplyPolicy.likelihood,fixedPolicy,choice] at live
    · change P.send n b s t = m ∧
        followsMessages P messages n b s k (t ++ [(m,a.val)]) rest at follows
      obtain ⟨rfl, follows⟩ := follows
      have transition : (fixedPolicy messages (P.reply n r)).transition t (P.send n b s t) (some a) ≠ 0 := by
        intro h
        apply live
        simp [ReplyPolicy.likelihood,h]
      have outcome : (some a : Option (↥messages)) = some ⟨P.reply n r t (P.send n b s t),mem⟩ := by
        by_contra different
        simp [fixedPolicy,choice,different] at transition
      have reply : a.val = P.reply n r t (P.send n b s t) := congrArg Subtype.val (Option.some.inj outcome)
      have restLive : (fixedPolicy messages (P.reply n r)).likelihood k (t ++ [(P.send n b s t,a.val)]) rest ≠ 0 := by
        intro h
        apply live
        simp [ReplyPolicy.likelihood,h]
      change completed k (t ++ [(P.send n b s t,a.val)]) rest = _
      rw [reply] at follows restLive ⊢
      exact ih _ _ follows restLive covered

private def honestAlphabet (P : BitProtocol) (n : ℕ) (r : Bits (P.receiverCoins n)) : Finset Message :=
  Finset.univ.biUnion fun (p : Bool × Bits (P.senderCoins n)) =>
    ((P.honestTranscript n p.1 p.2 r).map Prod.snd).toFinset

private theorem honestAlphabet_contains (P : BitProtocol) (n : ℕ) (r : Bits (P.receiverCoins n))
    (b : Bool) (s : Bits (P.senderCoins n)) (p : Message × Message) (h : p ∈ P.honestTranscript n b s r) :
    p.2 ∈ honestAlphabet P n r :=
  Finset.mem_biUnion.mpr ⟨(b,s),Finset.mem_univ _,List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,h,rfl⟩)⟩

/-- If every operational receiver has distance less than one, the honest
transcript supports intersect even for a single fixed receiver tape. -/
theorem opposite_of_distance_lt_one {P : BitProtocol} {n : ℕ} (correct : PerfectlyCorrect P)
    (bound : ∀ R : QuantumReceiver, (views P n R).traceDistance < 1) : OppositeOpenings P n := by
  let r : Bits (P.receiverCoins n) := fun _ => false
  let messages := honestAlphabet P n r
  let Q := fixedPolicy messages (P.reply n r)
  let p := probability P Q.receiver n
  have fromTape (b : Bool) (u : Label P n Q.receiver) (positive : p b u ≠ 0) :
      ∃ s : Bits (P.senderCoins n), completed (P.rounds n) [] u.val = some (P.honestTranscript n b s r) := by
    change probability P Q.receiver n b u ≠ 0 at positive
    rw [Q.probability] at positive
    have live : Q.likelihood (P.rounds n) [] u.val ≠ 0 := by
      intro dead
      simp [transcriptMass, dead] at positive
    have tape : ∃ s, followsMessages P messages n b s (P.rounds n) [] u.val := by
      by_contra! none
      simp [transcriptMass, none] at positive
    obtain ⟨s, follows⟩ := tape
    exact ⟨s,follows_fixed s r messages _ [] u.val follows live (honestAlphabet_contains P n r b s)⟩
  by_contra no
  have disjoint (u : Label P n Q.receiver) : p false u = 0 ∨ p true u = 0 := by
    by_contra! h
    obtain ⟨s₀,e₀⟩ := fromTape false u h.1
    obtain ⟨s₁,e₁⟩ := fromTape true u h.2
    let t₀ := P.honestTranscript n false s₀ r
    let t₁ := P.honestTranscript n true s₁ r
    have eq : t₀ = t₁ := Option.some.inj (e₀.symm.trans e₁)
    have accepted := correct n true s₁ r
    change P.verify n t₁ true (P.openBit n true s₁ t₁) = true at accepted
    rw [← eq] at accepted
    exact no ⟨t₀, P.openBit n false s₀ t₀, P.openBit n true s₁ t₀, correct n false s₀ r, accepted⟩
  have total : (∑ u : Label P n Q.receiver, |p false u - p true u|) = 2 := by
    calc
      _ = ∑ u : Label P n Q.receiver, (p false u + p true u) := by
        apply Finset.sum_congr rfl
        intro u _
        rcases disjoint u with h | h
        · have pos : 0 ≤ p true u := probability_nonneg P Q.receiver n true u
          simp [h,pos]
        · have pos : 0 ≤ p false u := probability_nonneg P Q.receiver n false u
          simp [h,pos]
      _ = _ := by
        rw [Finset.sum_add_distrib, sum_probability P Q.receiver n false, sum_probability P Q.receiver n true]
        norm_num
  have small := bound Q.receiver
  rw [traceDistance_views] at small
  change ENNReal.ofReal ((∑ u : Label P n Q.receiver, |p false u - p true u|)/2) < 1 at small
  rw [total] at small
  norm_num at small

theorem eventually_opposite {P : BitProtocol} {B : SenderSemantics} (correct : PerfectlyCorrect P)
    (hide : StatisticallyHiding B.execution P) : ∀ᶠ n in atTop, OppositeOpenings P n := by
  obtain ⟨ε, small, upper⟩ := hide
  have lim : Tendsto ε atTop (𝓝 0) := by simpa using small 0
  filter_upwards [lim.eventually_lt_const (by norm_num : (0 : ℝ≥0∞) < 1)] with n hn
  exact opposite_of_distance_lt_one correct fun R => (upper n R).trans_lt hn

/-- An unrestricted opening-test interpretation invalidates the commitment
conclusion independently of efficiency and without changing the receiver. -/
theorem not_mainClaim {d : ℕ → ℕ} {M : ComputationModel d} {f : FunctionFamily d}
    (hf : IsPostQuantumOWF M f) : ¬ MainClaim M allTests.execution := by
  intro claim
  obtain ⟨P, _, correct, hide, binding⟩ := claim f hf
  exact not_collapseBinding (eventually_opposite correct hide).frequently binding

end
end OwfCommit.BindingModelAdequacy
