import OwfCommit.Arguments.ArgumentReduction
import OwfCommit.Arguments.Soundness.SequentialSoundness
import Mathlib.Data.List.Nodup

/-!
# Honest graph protocol costs

The commitment count comes from the lexicographic edge schedule. The runtime
theorem composes supplied worst-case primitive bounds for honest execution.
-/

namespace OwfCommit.ProtocolCost

open HamiltonianProtocol SequentialSoundness
open scoped BigOperators

private def edgeCandidate {h : ℕ} (u v : Fin h) : Option (Edge h) :=
  if huv : u < v then some ⟨(u, v), huv⟩ else none

private theorem edgeCandidate_val {h : ℕ} {u v : Fin h} {e : Edge h}
    (he : e ∈ edgeCandidate u v) : e.val = (u, v) := by
  change edgeCandidate u v = some e at he
  unfold edgeCandidate at he
  split at he
  · exact congrArg Subtype.val (Option.some.inj he).symm
  · contradiction

theorem edgeOrder_nodup (h : ℕ) : (edgeOrder h).Nodup := by
  change ((List.finRange h).flatMap fun u =>
    (List.finRange h).filterMap (edgeCandidate u)).Nodup
  apply List.nodup_flatMap.mpr
  refine ⟨fun u _ => (List.nodup_finRange h).filterMap ?_, (List.nodup_finRange h).imp ?_⟩
  · intro v w e hv hw
    exact (congrArg Prod.snd (edgeCandidate_val hv)).symm.trans
      (congrArg Prod.snd (edgeCandidate_val hw))
  · intro u v huv e hu hv
    obtain ⟨a, _, ha⟩ := List.mem_filterMap.mp hu
    obtain ⟨b, _, hb⟩ := List.mem_filterMap.mp hv
    exact huv ((congrArg Prod.fst (edgeCandidate_val ha)).symm.trans
      (congrArg Prod.fst (edgeCandidate_val hb)))

theorem edgeOrder_length (h : ℕ) : (edgeOrder h).length = Fintype.card (Edge h) := by
  have he : (edgeOrder h).toFinset = Finset.univ := by
    ext e
    simp [mem_edgeOrder]
  rw [← List.toFinset_card_of_nodup (edgeOrder_nodup h), he, Finset.card_univ]

theorem card_edges (h : ℕ) : Fintype.card (Edge h) = h.choose 2 := by
  unfold Edge
  rw [Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin]

theorem card_edges_le (h : ℕ) : Fintype.card (Edge h) ≤ h ^ 2 := by
  calc
    _ ≤ Fintype.card (Fin h × Fin h) := Fintype.card_le_of_injective
      (fun e : Edge h => e.val) Subtype.val_injective
    _ = _ := by simp [Fintype.card_prod, pow_two]

def repeatedCommitmentCount (h rounds : ℕ) : ℕ :=
  rounds * (edgeOrder h).length

theorem repeatedCommitmentCount_eq (h rounds : ℕ) :
    repeatedCommitmentCount h rounds = rounds * h.choose 2 := by
  rw [repeatedCommitmentCount, edgeOrder_length, card_edges]

theorem scheduledCommitments_count {h rounds : ℕ}
    (record : Fin rounds → ArgumentReduction.RoundRecord h) :
    (∑ i, ((record i).commitments.inOrder).length) = repeatedCommitmentCount h rounds := by
  simp [Commitments.inOrder, repeatedCommitmentCount]

inductive Party where
  | prover
  | verifier

def externalInputSize {Input : Type*} (publicLength : ℕ → Input → ℕ)
    (privateLength : Party → ℕ → Input → ℕ) (party : Party) (n : ℕ) (x : Input) : ℕ :=
  n + publicLength n x + privateLength party n x + 1

def honestInputSize {Input : Type*} (publicLength : ℕ → Input → ℕ)
    (privateLength tapeLength : Party → ℕ → Input → ℕ) (party : Party) (n : ℕ) (x : Input) : ℕ :=
  externalInputSize publicLength privateLength party n x + tapeLength party n x

def PolynomialBudget {Input : Type*}
    (size cost : Party → ℕ → Input → ℕ) : Prop :=
  ∃ C d : ℕ, ∀ party n x, cost party n x ≤ C * (size party n x) ^ d

private theorem PolynomialBudget.add {Input : Type*} {size f g : Party → ℕ → Input → ℕ}
    (hs : ∀ p n x, 1 ≤ size p n x)
    (hf : PolynomialBudget size f) (hg : PolynomialBudget size g) :
    PolynomialBudget size (fun p n x => f p n x + g p n x) := by
  obtain ⟨A, a, hA⟩ := hf
  obtain ⟨B, b, hB⟩ := hg
  refine ⟨A+B, max a b, fun p n x => ?_⟩
  exact (add_le_add
      ((hA p n x).trans (Nat.mul_le_mul_left A
        (Nat.pow_le_pow_right (hs p n x) (le_max_left a b))))
      ((hB p n x).trans (Nat.mul_le_mul_left B
        (Nat.pow_le_pow_right (hs p n x) (le_max_right a b))))).trans_eq (add_mul ..).symm

private theorem PolynomialBudget.mul {Input : Type*} {size f g : Party → ℕ → Input → ℕ}
    (hf : PolynomialBudget size f) (hg : PolynomialBudget size g) :
    PolynomialBudget size (fun p n x => f p n x * g p n x) := by
  obtain ⟨A, a, hA⟩ := hf
  obtain ⟨B, b, hB⟩ := hg
  refine ⟨A*B, a+b, fun p n x => ?_⟩
  exact (Nat.mul_le_mul (hA p n x) (hB p n x)).trans_eq (by rw [pow_add]; ring)

/-- The clock comes from the chosen execution model. Initialization includes
the input reduction. Round overhead includes permutation sampling, bookkeeping
and the cycle test. The session budget includes one commitment and its possible
opening check, including their communication and local tape use. -/
structure CostRealization {Input : Type*} (publicLength : ℕ → Input → ℕ)
    (privateLength tapeLength : Party → ℕ → Input → ℕ) (vertices : ℕ → Input → ℕ)
    (time : Party → ℕ → Input → ℕ) where
  setup : Party → ℕ → Input → ℕ
  roundOverhead : Party → ℕ → Input → ℕ
  session : Party → ℕ → Input → ℕ
  verticesPolynomial : PolynomialBudget (honestInputSize publicLength privateLength tapeLength)
    (fun _ n x => vertices n x)
  setupPolynomial : PolynomialBudget (honestInputSize publicLength privateLength tapeLength) setup
  roundPolynomial : PolynomialBudget (honestInputSize publicLength privateLength tapeLength)
    roundOverhead
  sessionPolynomial : PolynomialBudget (honestInputSize publicLength privateLength tapeLength) session
  accounting : ∀ party n x, time party n x ≤ setup party n x + logSquaredRounds n *
    (roundOverhead party n x + (edgeOrder (vertices n x)).length * session party n x)

namespace CostRealization

variable {Input : Type*} {publicLength : ℕ → Input → ℕ}
  {privateLength tapeLength : Party → ℕ → Input → ℕ} {vertices : ℕ → Input → ℕ}
  {time : Party → ℕ → Input → ℕ}

theorem polynomial (C : CostRealization publicLength privateLength tapeLength vertices time) :
    PolynomialBudget (honestInputSize publicLength privateLength tapeLength) time := by
  let size := honestInputSize publicLength privateLength tapeLength
  have hsize (p n x) : n+1 ≤ size p n x := by
    unfold size honestInputSize externalInputSize
    omega
  have hpos (p n x) : 1 ≤ size p n x := (Nat.succ_le_succ (Nat.zero_le _)).trans (hsize p n x)
  have hrounds : PolynomialBudget size (fun _ n _ => logSquaredRounds n) :=
    ⟨1, 2, fun party n x => by
      rw [one_mul]
      exact (logSquaredRounds_le n).trans (Nat.pow_le_pow_left (hsize party n x) _)⟩
  have hvertices := C.verticesPolynomial.mul C.verticesPolynomial
  have hedges : PolynomialBudget size (fun _ n x => (edgeOrder (vertices n x)).length) := by
    obtain ⟨A, a, hA⟩ := hvertices
    refine ⟨A, a, fun p n x => ?_⟩
    change (edgeOrder (vertices n x)).length ≤ A * size p n x ^ a
    rw [edgeOrder_length]
    exact (card_edges_le _).trans (by simpa only [pow_two] using hA p n x)
  obtain ⟨A, a, hA⟩ := C.setupPolynomial.add hpos
    (hrounds.mul (C.roundPolynomial.add hpos (hedges.mul C.sessionPolynomial)))
  exact ⟨A, a, fun p n x => (C.accounting p n x).trans (hA p n x)⟩

/-- If the honest tape length is polynomial in the party's external input,
the same holds of its running time. Set the verifier's private input length
to zero when it receives only the public input. -/
theorem polynomial_in_input (C : CostRealization publicLength privateLength tapeLength vertices time)
    (tapes : PolynomialBudget (externalInputSize publicLength privateLength) tapeLength) :
    PolynomialBudget (externalInputSize publicLength privateLength) time := by
  let size := externalInputSize publicLength privateLength
  have positive (p n x) : 1 ≤ size p n x := by
    unfold size externalInputSize
    omega
  have identity : PolynomialBudget size size := ⟨1, 1, by simp⟩
  obtain ⟨B, b, hB⟩ := identity.add positive tapes
  obtain ⟨A, a, hA⟩ := C.polynomial
  refine ⟨A * B^a, b*a, fun p n x => ?_⟩
  calc
    _ ≤ A * (size p n x + tapeLength p n x)^a := hA p n x
    _ ≤ A * (B*(size p n x)^b)^a := Nat.mul_le_mul_left A (Nat.pow_le_pow_left (hB p n x) a)
    _ = _ := by rw [mul_pow, pow_mul, mul_assoc]

end CostRealization

end OwfCommit.ProtocolCost
