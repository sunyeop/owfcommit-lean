import OwfCommit.Strings.External.SignalSimultaneous

/-!
# Binding for jointly sampled public inputs and lengths

Fix the sender, then draw the unary input and session count together before
the interaction. The two numbers may be correlated, and their distribution
need not have an efficient sampler. The experiment runs exactly the chosen
number of sessions. Stopping in response to the transcript is outside this
experiment.
-/
namespace OwfCommit.PublicLength.Circuit

open WordAlgorithmGrowth (Poly)
open CircuitStringCommitment (Sender Eligible)
open FrontierCircuit.Strings (Uniform)
open StringCommitment (Generated)
open NPStreamGraphScore (scoreMean)
open ProtocolConstructionEndpoint (protocol)
open LengthNormalization (Secure)
open Filter
open scoped ENNReal
open private OwfCommit.PublicLength.Circuit.past from OwfCommit.Strings.External.SignalBudget

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000
set_option maxRecDepth 3200

variable {P : BitProtocol} {L G U : ℕ → ℕ}

/-- After reserving room for the unary input, the history and control word
at every reachable session boundary fit the circuit's input bounds. -/
theorem eligible_of_prefix_support {A : Sender L} (a : Uniform A) (M : Generated U) (n s l : ℕ)
    (input : s ≤ U n) (le : l ≤ L n) :
    ∀ x ∈ (prefixLaw P A n s l).support, Eligible P (reserve A U) ⟨n,x.1.1,x.1.2⟩ := by
  intro x hx
  obtain ⟨h,c⟩ := OwfCommit.PublicLength.Circuit.past (P := P) a M n s input l x hx
  exact ⟨c,h.le.trans (Nat.mul_le_mul_right _ le)⟩

private theorem average_bound {X : Type} [Fintype X] [Nonempty X] (μ : PMF X)
    (f : X → ℝ) {η : ℝ≥0∞} (bound : ∀ x, ENNReal.ofReal |f x| ≤ η) :
    ENNReal.ofReal |scoreMean μ f| ≤ ENNReal.ofReal (scoreMean μ (fun x => |f x|)) ∧
      ENNReal.ofReal (scoreMean μ (fun x => |f x|)) ≤ η := by
  unfold scoreMean
  simp only [tsum_fintype]
  constructor
  · apply ENNReal.ofReal_le_ofReal
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    simp only [abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
  · obtain ⟨x,_,h⟩ := Finset.exists_max_image Finset.univ (fun y => |f y|)
      Finset.univ_nonempty
    have total : ∑ y, (μ y).toReal = 1 := by
      have mass := μ.tsum_coe
      rw [tsum_fintype] at mass
      rw [← ENNReal.toReal_sum (fun i _ => μ.apply_ne_top i),mass,ENNReal.toReal_one]
    refine le_trans ?_ (bound x)
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ∑ y, (μ y).toReal * |f x| := Finset.sum_le_sum fun y hy =>
        mul_le_mul_of_nonneg_left (h y hy) ENNReal.toReal_nonneg
      _ = _ := by rw [← Finset.sum_mul,total,one_mul]

/-- Pairs of a public input `s ≤ G n` and a session count `l ≤ L n`.
Either number may be zero. -/
abbrev Choices (L G : ℕ → ℕ) (n : ℕ) := Fin (G n+1) × Fin (L n+1)

/-- Signed opening gap conditional on the chosen input and session count. -/
def payoff (P : BitProtocol) (A : Sender L) (n : ℕ) (i : Choices L G n) :=
  prefixGap P A n i.1.val i.2.val (Nat.le_of_lt_succ i.2.isLt)

/-- For a fixed sender, one negligible function bounds the expectation of
the absolute conditional gap for every joint distribution. It therefore
also bounds the absolute gap of the mixed experiment. -/
theorem Simultaneous.mean_abs_gap_le (h : Simultaneous P L G) (A : Sender L) (a : Uniform A) :
    ∃ η : ℕ → ℝ≥0∞, Negligible η ∧ ∀ n (μ : PMF (Choices L G n)),
      ENNReal.ofReal |scoreMean μ (payoff P A n)| ≤
        ENNReal.ofReal (scoreMean μ (fun i => |payoff P A n i|)) ∧
      ENNReal.ofReal (scoreMean μ (fun i => |payoff P A n i|)) ≤ η n := by
  obtain ⟨η,small,b⟩ := h A a
  exact ⟨η,small,fun n μ => average_bound μ (payoff P A n) fun i =>
    b n _ (Nat.le_of_lt_succ i.1.isLt) _ (Nat.le_of_lt_succ i.2.isLt)⟩

/-- Security for externally scheduled strings, including binding when the
sender receives the length itself or a separate unary input. The uniform
bound covers all shorter prefixes. The cost guarantee covers reachable
calls after reserving space for the largest permitted input. -/
structure Complete (P : BitProtocol) : Prop where
  ordinary : LengthCircuit.Complete P
  supplied : ∀ m, Poly id m → Binding P m m
  separate : ∀ m g, Poly id m → Poly id g → Binding P m g
  uniform : ∀ L G, Poly id L → Poly id G → Simultaneous P L G
  cost : ∀ L G, Poly id L → Poly id G → ∀ A : Sender L, Uniform A →
    ∃ U, Generated U ∧ (∀ n, G n ≤ U n) ∧ Covers P A U

/-- The same bit protocol obtained from the one-way function satisfies
all public-input and length guarantees. -/
theorem security_with_public_input {d : ℕ → ℕ} {f : FunctionFamily d} (h : Secure f) :
    Complete (protocol h) := by
  have ok := StringCommitment.public_protocol h
  have one := FixedExecution.collapse_binding h
  have bind := (FrontierCircuit.Device.binding_machine_iff _
    (StringCommitment.length_poly ok.rounds)).mpr one
  exact ⟨LengthCircuit.security_for_external_lengths h,fun _ p => public_length ok bind p,
    fun _ _ p q => binding ok bind p q,fun _ _ p q => simultaneous ok one p q,
    fun _ _ p q _ a => exists_generated_capacity ok a p q⟩

end
end OwfCommit.PublicLength.Circuit
