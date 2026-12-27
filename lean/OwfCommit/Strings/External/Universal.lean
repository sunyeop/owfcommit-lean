import OwfCommit.Strings.External.Pool
import OwfCommit.Strings.External.BridgeEnvelope

/-!
# Collapse binding for externally scheduled strings

A polynomial bound lets the reduction generate an upper bound `U n` even
when the scheduled length itself cannot be generated. The bit sender draws
a position before the interaction. Afterwards it uses fresh random bits
to choose a length containing that position. Its nonnegative opening gap
controls the squared string gap at every length up to `U n`.
-/
namespace OwfCommit.LengthPool

open StringCommitment (Sender Uniform Public Generated gap indexWidth Binding)
open LengthBridge
open SharedOpeningProgram (Hardware)
open FixedExecution (execution)
open WordAlgorithmGrowth (Poly)
open scoped ENNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {P : BitProtocol} {m U : ℕ → ℕ}

/-- Extend the opening procedure to all indices, agreeing on the original
ones. One hardware sender then bounds all lengths simultaneously, with a
factor for each of the two padded draws. -/
theorem exists_bit_sender_for_all_lengths (ok : Public P) (M : Generated U) (A : Sender m) (a : Uniform A) :
    ∃ (R : Response A) (B : Hardware), Agrees A R ∧ (∀ g, Uniform (resize A R g)) ∧
      ∀ n, 0 ≤ (execution.openingTest P B n).signedGap P n ∧
        ∀ l ≤ U n, (gap P (resize A R (fun _ => l)) n)^2 ≤
          2 * (U n : ℝ) * (2^indexWidth (U n) : ℝ)^2 *
            (execution.openingTest P B n).signedGap P n := by
  obtain ⟨R,right,all⟩ := extend_sender a
  obtain ⟨B,h⟩ := exists_bit_sender_with_pooled_gap P A R U ok a (all U) M
  refine ⟨R,B,right,all,fun n => ?_⟩
  rw [h]
  exact ⟨LengthAverage.mean_nonneg _ _ (nonnegative P A R U n), gap_sq_le_pooled_gap P A R U n⟩

/-- Generate the polynomial upper bound `c * (n + 1)^k` using its fixed
coefficients. The program never queries the length schedule `m`. -/
theorem exists_generated_upper_bound (poly : Poly id m) : ∃ U, Generated U ∧ ∀ n, m n ≤ U n := by
  obtain ⟨c,k,cap⟩ := poly
  refine ⟨fun n => c * (n+1)^k, ?_, cap⟩
  have r := ArgumentImplementationJobs.unary_room id
  exact WordAlgorithmMul.times r (WordAlgorithmJoin.number r c)
    (WordAlgorithmMul.power r (WordAlgorithmJoin.plus r TerminalCircuitOutput.clock
      (WordAlgorithmJoin.number r 1)) k)

/-- Bit binding implies binding at every polynomially bounded external
length. Specialize the common estimate to the actual count `m n`. -/
theorem binding (ok : Public P) (single : CollapseBinding execution P) (poly : Poly id m) :
    Binding P m := by
  obtain ⟨U,M,cap⟩ := exists_generated_upper_bound poly
  intro A a
  obtain ⟨R,B,right,_,h⟩ := exists_bit_sender_for_all_lengths ok M A a
  apply LengthAverage.negligible (StringCommitment.length_poly M) (gap P A)
    (fun n => (execution.openingTest P B n).signedGap P n) _ (single B)
  intro n
  rw [resize_gap P (g := fun _ => m n) right (n := n) rfl]
  exact (h n).2 (m n) (cap n)

/-- For a fixed sender with uniform openings through `U n`, one negligible
bound covers every length from zero to `U n`. -/
theorem simultaneous (ok : Public P) (single : CollapseBinding execution P)
    (poly : Poly id U) : SimultaneousBinding P U :=
  binding_iff_envelope.mp fun _ le => binding ok single (poly.mono le)

/-- The uniform mean of the squared advantages over all admissible lengths,
including the empty length, is negligible. -/
theorem negligible_mean_square (ok : Public P) (single : CollapseBinding execution P)
    (poly : Poly id U) {base : ℕ → ℕ} (A : Sender base) (R : Response A)
    (a : Uniform (resize A R U)) :
    Negligible (lengthMean U (fun n l => (advantageAt P A R n l)^2)) :=
  (binding_iff_mean_square poly).mp
    (binding_iff_envelope.mpr (simultaneous ok single poly)) A R a

end
end OwfCommit.LengthPool
