import OwfCommit.Strings.Average

/-!
# A nonnegative observable for each single-bit opening hybrid

The source subspace requires a jointly valid opening with current bit
zero and a given preceding prefix. The destination asks only for the
current bit to verify as one. The other openings need not remain valid
after the reflection.
-/
namespace OwfCommit.LengthPositive

open Matrix ProverInstruments
open EdgeDephasing (selection selection_pos)
open CHVBranchTransport (embed)
open StringCommitment (Sender Row valid slot earlier outputs test)
open scoped ComplexOrder

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 530000

variable {d k : ℕ}

def reflect (E : Operator d) : Operator d := 1 - (2 : ℂ) • E

def source (ok bit : Fin d → Bool) (tag : Fin d → Bits k) (y : Bits k) (j : Fin d) : Bool :=
  (ok j && !(bit j)) && decide (tag j = y)

/-- Half the weight of the target subspace after applying `R` on the left
and its adjoint on the right. The input may be subnormalized. -/
def mass (goal : Fin d → Bool) (R σ : Operator d) : ℝ :=
  (selection goal (embed R σ)).trace.re / 2

/-- Select jointly valid openings with current bit zero, grouped by prefix.
Sum their transition weights into the target subspace. -/
def delta (ok goal bit : Fin d → Bool) (tag : Fin d → Bits k) (R σ : Operator d) : ℝ :=
  ∑ y, mass goal R (selection (source ok bit tag y) σ)

theorem mass_nonneg (goal : Fin d → Bool) (R : Operator d) {σ : Operator d}
    (h : σ.PosSemidef) : 0 ≤ mass goal R σ :=
  div_nonneg (Complex.nonneg_iff.mp
    (selection_pos goal (h.mul_mul_conjTranspose_same R)).trace_nonneg).1 (by norm_num)

theorem delta_nonneg (ok goal bit : Fin d → Bool) (tag : Fin d → Bits k)
    (R : Operator d) {σ : Operator d} (h : σ.PosSemidef) : 0 ≤ delta ok goal bit tag R σ :=
  Finset.sum_nonneg fun _ _ => mass_nonneg goal R (selection_pos _ h)

variable {m : ℕ → ℕ} (P : BitProtocol) (A : Sender m) (n : ℕ) (x : Row)

/-- At the destination only coordinate `i` must open successfully to one. -/
def goal (i : Fin (m n)) (j : Fin (2^A.width n)) : Bool :=
  P.verify n (slot P n i.val x.1) (outputs A n x j i).1 (outputs A n x j i).2 &&
    (outputs A n x j i).1

/-- Nonnegative coordinate score obtained by applying `I - 2E`, where `E`
is the continuation effect, and summing transition weights over prefixes. -/
def positive (ρ : State (2^A.width n)) (i : Fin (m n)) : ℝ :=
  delta (valid P A n x) (goal P A n x i) (fun j => (outputs A n x j i).1)
    (earlier A n x i) (reflect (test P A n x ρ).effect) (test P A n x ρ).state

theorem positive_nonneg (ρ : State (2^A.width n)) (i : Fin (m n)) :
    0 ≤ positive P A n x ρ i :=
  delta_nonneg _ _ _ _ _ (test P A n x ρ).state_pos

end
end OwfCommit.LengthPositive
