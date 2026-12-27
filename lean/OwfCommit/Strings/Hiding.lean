import OwfCommit.Simulation.MatrixSessionHybrid
import OwfCommit.Commitment.ExponentialHiding
import OwfCommit.Commitment.HidingBound

/-!
# Statistical hiding for sequential string commitments

The receiver may choose its instruments from the entire public history,
retain quantum memory entangled with a reference and abort early. The
record includes the last session even on abort. The sender uses a fresh
uniform tape at each position.

Each terminal path labels one classical block of the joint state. The two
strings induce the same conditional density within each block. A test of
the recorded path therefore attains the full trace distance, and the
sequential hybrid bound applies to that test.
-/

namespace OwfCommit.StringHiding

open ClassicalInteraction MatrixSessionHybrid Filter
open scoped ENNReal Classical

noncomputable section

/-- A session records both parties' messages, including the abort outcome.
The reply alphabet is fixed by the strategy and earlier records. -/
abbrev Session (P : BitProtocol) (n : ℕ) :=
  Σ replies : Finset Message, PublicTrace (↥replies) (P.rounds n)

abbrev History (P : BitProtocol) (n : ℕ) := List (Session P n)

/-- Dimensions and initial state are arbitrary at each security parameter.
An instrument within a session sees that session's running transcript too. -/
structure Receiver (P : BitProtocol) (n m : ℕ) where
  d : ℕ
  r : ℕ
  initial : Density d r
  step : Fin m → History P n → Step d

/-- A finite tree of classical paths with their joint terminal densities.
Injectivity ensures that a path label reveals only the full classical record. -/
structure Law (P : BitProtocol) (n m d r : ℕ) where
  Path : Type
  [finite : Fintype Path]
  record : Path → History P n
  injective : Function.Injective record
  state : Path → Density d r
  prob : Bits m → Path → ℝ
  nonneg : ∀ x p, 0 ≤ prob x p
  total : ∀ x, ∑ p, prob x p = 1

attribute [instance] Law.finite

variable {P : BitProtocol} {n m d r : ℕ}

namespace Law

def leaf (ρ : Density d r) : Law P n m d r where
  Path := Unit
  record _ := []
  injective := fun _ _ _ => Subsingleton.elim _ _
  state _ := ρ
  prob _ _ := 1
  nonneg _ _ := zero_le_one
  total _ := by simp

def entry (R : QuantumReceiver) (u : Label P n R) : Session P n :=
  ⟨R.messages, u.val⟩

private theorem entry_injective (R : QuantumReceiver) :
    Function.Injective (entry (P := P) (n := n) R) := by
  intro u v h
  exact Subtype.ext (eq_of_heq (Sigma.mk.inj h).2)

/-- One fresh session followed by its outcome-dependent continuation. -/
def node (i : Fin m) (R : QuantumReceiver) (T : Label P n R → Law P n m d r) :
    Law P n m d r where
  Path := Σ u, (T u).Path
  record p := entry R p.1 :: (T p.1).record p.2
  injective := by
    rintro ⟨u,p⟩ ⟨v,q⟩ h
    obtain ⟨h₁,h₂⟩ := List.cons.inj h
    have huv : u = v := entry_injective R h₁
    subst v
    exact congrArg (Sigma.mk u) ((T u).injective h₂)
  state p := (T p.1).state p.2
  prob x p := probability P R n (x i) p.1 * (T p.1).prob x p.2
  nonneg x p := mul_nonneg (probability_nonneg ..) ((T p.1).nonneg x p.2)
  total x := by
    rw [Fintype.sum_sigma]
    simp only [← Finset.mul_sum, Law.total, mul_one]
    exact sum_probability P R n (x i)

def score (D : Law P n m d r) (x : Bits m) (h : History P n)
    (test : History P n → ℝ) : ℝ :=
  ∑ p, D.prob x p * test (h ++ D.record p)

theorem score_leaf (ρ : Density d r) (x : Bits m) (h : History P n)
    (test : History P n → ℝ) : (leaf ρ).score x h test = test h := by
  change (∑ _ : Unit, (1 : ℝ) * test (h ++ [])) = test h
  simp

theorem score_node (i : Fin m) (R : QuantumReceiver) (T : Label P n R → Law P n m d r)
    (x : Bits m) (h : History P n) (test : History P n → ℝ) :
    (node i R T).score x h test =
      ∑ u, probability P R n (x i) u * (T u).score x (h ++ [entry R u]) test := by
  change (∑ p : Σ u, (T u).Path, probability P R n (x i) p.1 * (T p.1).prob x p.2 *
    test (h ++ entry R p.1 :: (T p.1).record p.2)) = _
  rw [Fintype.sum_sigma]
  simp only [score, Finset.mul_sum, mul_assoc, List.append_assoc, List.cons_append, List.nil_append]

/-- The two states are block diagonal in the full terminal record, with
the complete receiver and reference registers in each block. -/
def views (D : Law P n m d r) (a b : Bits m) : ReceiverViews :=
  TranscriptDistance.views (fun t => D.prob (if t then b else a))
    (fun p => jointToOperator (D.state p).matrix)
    (fun _ => D.nonneg _) (fun _ => D.total _)
    (fun p => jointToOperator_pos (D.state p).positive)
    (fun p => (trace_jointToOperator _).trans (D.state p).normalized)

/-- The event selecting paths with larger mass for the second message.
It is a test of the observed history alone. -/
def event (D : Law P n m d r) (a b : Bits m) (h : History P n) : ℝ :=
  if ∃ p, D.record p = h ∧ D.prob a p ≤ D.prob b p then 1 else 0

theorem event_range (D : Law P n m d r) (a b : Bits m) (h : History P n) :
    D.event a b h ∈ Set.Icc (0 : ℝ) 1 := by
  unfold event
  split <;> simp

private theorem event_record (D : Law P n m d r) (a b : Bits m) (p : D.Path) :
    D.event a b (D.record p) = if D.prob a p ≤ D.prob b p then 1 else 0 := by
  simp only [event, D.injective.eq_iff, exists_eq_left]

private theorem event_gap (D : Law P n m d r) (a b : Bits m) :
    (∑ p, |D.prob a p - D.prob b p|) / 2 =
      D.score b [] (D.event a b) - D.score a [] (D.event a b) := by
  have h (p : D.Path) :
      |D.prob a p - D.prob b p| =
        2 * (D.prob b p * D.event a b (D.record p) - D.prob a p * D.event a b (D.record p)) +
        (D.prob a p - D.prob b p) := by
    rw [event_record]
    split <;> rename_i hp
    · rw [abs_of_nonpos (sub_nonpos.mpr hp)]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hp))]
      ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    D.total, score, List.nil_append]
  ring

/-- A common conditional state for each path makes the optimal distinguishing
bias equal to the trace distance, even in the presence of a reference. -/
theorem distance_eq (D : Law P n m d r) (a b : Bits m) :
    (D.views a b).traceDistance =
      ENNReal.ofReal |D.score b [] (D.event a b) - D.score a [] (D.event a b)| := by
  rw [views, TranscriptDistance.traceDistance_views, ← event_gap]
  change ENNReal.ofReal ((∑ p, |D.prob a p - D.prob b p|) / 2) = _
  rw [abs_of_nonneg (show 0 ≤ (∑ p, |D.prob a p - D.prob b p|) / 2 by positivity)]

end Law

namespace Receiver

variable (D : Receiver P n m)

/-- Apply the actual receiver instrument and normalize its joint branch.
The updated state is independent of the bit once the transcript is given. -/
def next (i : Fin m) (h : History P n) (ρ : Density D.d D.r)
    (u : Label P n ((D.step i h).receiver ρ)) : Density D.d D.r where
  matrix := conditional P ((D.step i h).receiver ρ) n u
  positive := conditional_pos P ((D.step i h).receiver ρ) n u
  normalized := conditional_trace P ((D.step i h).receiver ρ) n u

/-- Sequential execution stops on the first abort. Otherwise the next
session sees the extended record and the updated quantum memory. -/
def run : List (Fin m) → History P n → Density D.d D.r → Law P n m D.d D.r
  | [], _, ρ => Law.leaf ρ
  | i :: rest, h, ρ =>
    Law.node i ((D.step i h).receiver ρ) fun u =>
      if MatrixSessionHybrid.PublicTrace.aborted u.val then Law.leaf (D.next i h ρ u)
      else run rest (h ++ [Law.entry ((D.step i h).receiver ρ) u]) (D.next i h ρ u)

/-- Actual public history is accumulated from left to right. The plan has
no retained tapes, so its branch masses are fresh-session probabilities. -/
def plan (test : History P n → ℝ) (hr : ∀ h, test h ∈ Set.Icc (0 : ℝ) 1) :
    Plan P n m D.d D.r (History P n) where
  step := D.step
  advance i h u := h ++ [⟨(D.step i h).messages, u⟩]
  retained _ := none
  test h _ := test h
  test_range h _ := hr h

theorem score_run (test : History P n → ℝ) (hr : ∀ h, test h ∈ Set.Icc (0 : ℝ) 1)
    (x : Bits m) (ls : List (Fin m)) (h : History P n) (ρ : Density D.d D.r) :
    (D.run ls h ρ).score x h test = (D.plan test hr).run x ls h ρ := by
  induction ls generalizing h ρ with
  | nil => exact Law.score_leaf ρ x h test
  | cons i rest ih =>
    rw [run, Law.score_node, Plan.run_cons]
    apply Finset.sum_congr rfl
    intro u _
    change probability P ((D.step i h).receiver ρ) n (x i) u * _ =
      probability P ((D.step i h).receiver ρ) n (x i) u * _
    apply congrArg (_ * ·)
    unfold Plan.after
    by_cases ha : MatrixSessionHybrid.PublicTrace.aborted u.val = true
    · erw [ite_eq_left ha, ite_eq_left ha]
      exact Law.score_leaf _ _ _ _
    · erw [ite_eq_right ha, ite_eq_right ha]
      exact ih _ _

end Receiver

/-- The final joint views for two equal-length strings. The same strategy
and initial joint density are used in both experiments. -/
def views (P : BitProtocol) (n : ℕ) {l : ℕ} (D : Receiver P n l) (a b : Bits l) :
    ReceiverViews :=
  (D.run (List.finRange l) [] D.initial).views a b

/-- A one-session distance bound `ε` gives a bound of `m * ε` on the
joint final views. The receiver may adapt to the complete history, abort
early and retain a register entangled with a reference. -/
theorem distance_le {ε : ℝ≥0∞}
    (hide : ∀ R, (ClassicalInteraction.views P n R).traceDistance ≤ ε)
    (D : Receiver P n m) (a b : Bits m) :
    (views P n D a b).traceDistance ≤ (m : ℝ≥0∞) * ε := by
  let L := D.run (List.finRange m) [] D.initial
  let test := L.event a b
  have hr : ∀ h, test h ∈ Set.Icc (0 : ℝ) 1 := L.event_range a b
  rw [views, Law.distance_eq]
  change ENNReal.ofReal |L.score b [] test - L.score a [] test| ≤ _
  unfold L
  rw [D.score_run test hr, D.score_run test hr]
  have fresh : ∀ i s, (D.plan test hr).retained i = some s → a i = b i := by
    intro i s h
    cases h
  exact ((D.plan test hr).matrixHybrids a b [] D.initial fresh).bias_le hide

/-- A common bound over all adaptive receivers and both messages at each
length, measured on the complete classical and quantum view. -/
def Hiding (P : BitProtocol) (m : ℕ → ℕ) : Prop :=
  ∃ η : ℕ → ℝ≥0∞, Negligible η ∧
    ∀ n (D : Receiver P n (m n)) (a b : Bits (m n)), (views P n D a b).traceDistance ≤ η n

/-- A polynomial upper bound on the number of sessions suffices for
statistical hiding. The proof compares two strings of the same length
without computing that length from the security parameter. -/
theorem «hiding» {m : ℕ → ℕ} (poly : ∃ C k : ℕ, ∀ n, m n ≤ C * (n+1)^k)
    (hide : ∃ ε : ℕ → ℝ≥0∞, Negligible ε ∧
      ∀ n R, (ClassicalInteraction.views P n R).traceDistance ≤ ε n) :
    Hiding P m := by
  obtain ⟨C,k,hm⟩ := poly
  obtain ⟨ε,negl,uniform⟩ := hide
  refine ⟨fun n => (m n : ℝ≥0∞) * ε n, ?_, fun n D a b => distance_le (uniform n) D a b⟩
  apply negligible_of_eventual_upper_bound (negligible_shifted_pow_mul negl (k+1))
  filter_upwards [eventually_ge_atTop C] with n hn
  have hm' : m n ≤ (n+1)^(k+1) := by
    rw [pow_succ']
    exact (hm n).trans (Nat.mul_le_mul_right _ (hn.trans (Nat.le_succ _)))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm') zero_le

end
end OwfCommit.StringHiding
