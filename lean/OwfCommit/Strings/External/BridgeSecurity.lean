import OwfCommit.Strings.External.Bridge
import OwfCommit.Strings.External.BridgeBinding
import OwfCommit.Strings.Costs

/-!
# String security with a public length supplied separately

One polynomial envelope bounds the honest calls and one negligible
function bounds hiding, simultaneously for every length below it.
These bounds charge the individual protocol operations. They do not
claim that the length can be reconstructed from n.
-/
namespace OwfCommit.LengthBridge

open Filter
open scoped ENNReal
open WordAlgorithmGrowth (Poly const)
open WordAlgorithmTrace (record)
open HonestImplementationTiming (Protocol Charged)
open HonestImplementationRuntime (Called)
open HonestArgumentCost (LocalCosts)
open StringCommitment (Generated Correct Binding honestBudget)
open StringHiding (Receiver views Hiding)
open FixedExecution (execution)
open ProtocolConstructionEndpoint (protocol)
open LengthNormalization (Secure)

variable {P : BitProtocol} {m L : ℕ → ℕ}

/-- One error bound applies simultaneously at all admissible lengths,
including zero, with arbitrary adaptive strategies and references. -/
def UniformHiding (P : BitProtocol) (L : ℕ → ℕ) : Prop :=
  ∃ η : ℕ → ℝ≥0∞, Negligible η ∧ ∀ n l, l ≤ L n →
    ∀ (D : Receiver P n l) (a b : Bits l), (views P n D a b).traceDistance ≤ η n

theorem uniform_hiding (poly : Poly id L) (hide : StatisticallyHiding execution P) :
    UniformHiding P L := by
  obtain ⟨ε, negl, one⟩ := hide
  refine ⟨fun n => (L n : ℝ≥0∞) * ε n, ?_, ?_⟩
  · obtain ⟨C, k, bound⟩ := poly
    apply negligible_of_eventual_upper_bound (negligible_shifted_pow_mul negl (k+1))
    filter_upwards [eventually_ge_atTop C] with n hn
    have size : L n ≤ (n+1)^(k+1) := by
      rw [pow_succ']
      exact (bound n).trans (Nat.mul_le_mul_right _ (hn.trans (Nat.le_succ _)))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) zero_le
  · intro n l le D a b
    exact (StringHiding.distance_le (one n) D a b).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast le) zero_le)

theorem UniformHiding.specialize (all : UniformHiding P L) (le : ∀ n, m n ≤ L n) :
    Hiding P m := by
  obtain ⟨η, small, h⟩ := all
  exact ⟨η, small, fun n => h n _ (le n)⟩

/-- With the length supplied, one set of machines and one budget cover
all honest calls for all messages and all independent tape values. -/
def PublicLengthCosts (P : BitProtocol) (L : ℕ → ℕ) : Prop :=
  ∃ (E : Protocol P) (K : LocalCosts P), Charged E K ∧ Poly id (honestBudget E K L) ∧
    ∀ n l, l ≤ L n → ∀ (b : Bits l) (s : Fin l → Bits (P.senderCoins n))
        (r : Fin l → Bits (P.receiverCoins n)),
      let t := fun i => P.honestTranscript n (b i) (s i) (r i)
      (∀ i, (t i).length = P.rounds n ∧
        (∀ j : Fin (P.rounds n),
          let p := (t i).take j.val
          let w := P.send n (b i) (s i) p
          Called E.code.send n p (b i) (List.ofFn (s i)) [] w (K.send n) ∧
          Called E.code.reply n p false (List.ofFn (r i)) w (P.reply n (r i) p w) (K.reply n)) ∧
        let v := P.openBit n (b i) (s i) (t i)
        Called E.code.opening n (t i) (b i) (List.ofFn (s i)) [] v (K.opening n) ∧
        Called E.code.verify n (t i) (b i) [] v [P.verify n (t i) (b i) v] (K.verify n)) ∧
      (∑ i, ((t i).length + P.senderCoins n + P.receiverCoins n + (record (t i)).length +
        ((t i).length * (K.send n + K.reply n) + K.opening n + K.verify n))) ≤
          honestBudget E K L n

theorem public_costs (eff : HonestImplementationTiming.Efficient P) (poly : Poly id L) :
    PublicLengthCosts P L := by
  obtain ⟨E⟩ := eff
  let K := E.costs (fun _ => 0) (const id 0)
  have H : Charged E K := HonestImplementationTiming.charged E _ (const id 0)
  refine ⟨E, K, H, ?_, ?_⟩
  · have D := ((E.scale.rounds.add E.scale.sender).add E.scale.receiver).add E.scale.polynomial
    exact poly.mul (D.add ((E.scale.rounds.add (const id 1)).mul K.callsPolynomial))
  intro n l le b s r t
  constructor
  · intro i
    have calls := HonestImplementationTiming.honest E H n (b i) (s i) (r i)
    exact ⟨HonestImplementationScale.length .., fun j => calls.1 j.val, calls.2⟩
  · have copies (x : ℕ) : (∑ _ : Fin l, x) ≤ L n * x := by
      simpa using Nat.mul_le_mul_right x le
    apply le_trans _ (copies _)
    apply Finset.sum_le_sum
    intro i _
    rw [show (t i).length = P.rounds n from HonestImplementationScale.length ..]
    apply Nat.add_le_add (Nat.add_le_add_left (E.scale.history n (b i) (s i) (r i)) _)
    rw [Nat.succ_mul]
    simp only [Nat.mul_add]
    omega

variable {d : ℕ → ℕ} {f : FunctionFamily d}

/-- The same protocol has correctness for every length function.
For each polynomial envelope it also has simultaneous resource and
trace distance bounds over all admissible external lengths. -/
theorem public_lengths (hf : Secure f) (poly : Poly id L) :
    (∀ m, Correct (protocol hf) m) ∧ PublicLengthCosts (protocol hf) L ∧
      UniformHiding (protocol hf) L := by
  obtain ⟨eff, correct, hide, _⟩ := FixedExecution.commitment hf
  exact ⟨fun _ n b s r => StringOpening.perfect correct n b s r,
    public_costs eff poly, uniform_hiding poly hide⟩

/-- A finite menu of uniformly generated schedules suffices for all
three security properties. The menu choice need not be computable. -/
theorem strings_of_cover (hf : Secure f) {ι : Type} [Finite ι]
    (lengths : ι → ℕ → ℕ) (computed : ∀ i, Generated (lengths i))
    (cover : ∀ n, ∃ i, m n = lengths i n) :
    PublicLengthCosts (protocol hf) m ∧ Correct (protocol hf) m ∧
      Hiding (protocol hf) m ∧ Binding (protocol hf) m := by
  let _ := Fintype.ofFinite ι
  have poly : Poly id m := by
    have sum (s : Finset ι) : Poly id (fun n => ∑ i ∈ s, lengths i n) := by
      classical
      induction s using Finset.induction_on with
      | empty => simpa using const (id : ℕ → ℕ) 0
      | @insert i s fresh ih =>
        have p : Poly id (lengths i) := StringCommitment.length_poly (computed i)
        simpa only [Finset.sum_insert fresh] using p.add ih
    apply (sum Finset.univ).mono
    intro n
    obtain ⟨i, same⟩ := cover n
    rw [same]
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (lengths j n)) (Finset.mem_univ i)
  obtain ⟨correct, cost, hide⟩ := public_lengths hf poly
  exact ⟨cost, correct m, hide.specialize (fun _ => le_rfl),
    binding_of_cover lengths (Eventually.of_forall cover)
      (fun i => (StringCommitment.security_of_generated_length hf (computed i)).2.2)⟩

/-- A strictly increasing length between `2*n + 1` and `2*n + 2` can lack a
uniform generator. The protocol still has correctness, hiding, binding and
polynomial honest costs for the supplied length. The stronger efficiency
predicate also requires generation from `n`, so it fails for this schedule. -/
theorem separation (hf : Secure f) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ (∀ n, 2*n+1 ≤ m n ∧ m n ≤ 2*n+2) ∧
      ¬Generated m ∧ ¬StringCommitment.Efficient (protocol hf) m ∧
      PublicLengthCosts (protocol hf) m ∧ Correct (protocol hf) m ∧
      Hiding (protocol hf) m ∧ Binding (protocol hf) m := by
  obtain ⟨m, mono, bounds, poly, miss⟩ := increasing_counterexample
  have no : ¬Generated m := fun h => (miss m h).exists.elim (fun _ e => e rfl)
  obtain ⟨correct, cost, hide⟩ := public_lengths hf poly
  refine ⟨m, mono, bounds, no, fun eff => no eff.1, cost, correct m,
    hide.specialize (fun _ => le_rfl), ?_⟩
  have F := ArgumentImplementationJobs.unary_room id
  have base : Generated (fun n => 2*n+1) :=
    WordAlgorithmJoin.plus F
      (WordAlgorithmMul.times F (WordAlgorithmJoin.number F 2) TerminalCircuitOutput.clock)
      (WordAlgorithmJoin.number F 1)
  apply binding_nearby (StringCommitment.public_protocol hf) (FixedExecution.commitment hf).2.2.2 base 1
  exact Eventually.of_forall fun n => ⟨(bounds n).1.trans (Nat.le_succ _), (bounds n).2⟩

end OwfCommit.LengthBridge
