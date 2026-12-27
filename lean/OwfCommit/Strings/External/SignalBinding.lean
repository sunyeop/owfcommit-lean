import OwfCommit.Strings.External.SignalPool
import OwfCommit.Strings.External.Universal

/-!
# Security when the sender reads the chosen length

Reserve enough space for the entire range of possible inputs. This
leaves the quantum operation and distribution of every session
unchanged. Thus the reduction controls the exact, untruncated game.
-/
namespace OwfCommit.PublicLength

open StringCommitment (Sender Uniform Public Generated indexWidth)
open LengthBridge (resize Response Agrees extend_sender)
open SharedOpeningProgram (Hardware)
open FixedExecution (execution)
open WordAlgorithmGrowth (Poly)
open scoped ENNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 790000
set_option maxRecDepth 3100

variable {P : BitProtocol} {m U g : ℕ → ℕ}

theorem widen_input (P : BitProtocol) (A : Sender m) (U : ℕ → ℕ)
    (n s : ℕ) (a : Uniform A) : gap P (widen A U) n s = gap P A n s := by
  rw [gap,gap,law,law,widen_batch P A U n _ _ a]
  rfl

/-- A single bit sender bounds the squared gap for every input and count
up to `U n`. The cube of the padded range accounts for three independent
random tapes used for the input, position and length. The reduction
generates the upper bound without computing either external schedule. -/
theorem exists_bit_sender_for_all_inputs (ok : Public P) (M : Generated U) (A : Sender m) (a : Uniform A) :
    ∃ (R : Response A) (B : Hardware), Agrees A R ∧ (∀ L, Uniform (resize A R L)) ∧
      ∀ n, 0 ≤ (execution.openingTest P B n).signedGap P n ∧
        ∀ s ≤ U n, ∀ l ≤ U n, (gap P (resize A R (fun _ => l)) n s)^2 ≤
          2 * (U n : ℝ) * (2^indexWidth (U n) : ℝ)^3 *
            (execution.openingTest P B n).signedGap P n := by
  obtain ⟨R,right,all⟩ := extend_sender a
  obtain ⟨B,h⟩ := exists_bit_sender_with_pooled_gap P (widen A U) R U ok (widen_uniform a M)
    (widen_uniform (all U) M) M
  refine ⟨R,B,right,all,fun n => ?_⟩
  rw [h]
  refine ⟨loss_nonnegative _ _ _ _ _,?_⟩
  intro s hs l hl
  rw [← widen_input P _ U n s (all (fun _ => l))]
  exact gap_sq_le_pooled_gap P (widen A U) R U n (widen_uniform a M) s l
    (hs.trans (Nat.le_add_left _ _)) hs hl

/-- Two polynomially bounded schedules admit one uniformly generated
upper bound, even if the schedules themselves lack generators. -/
theorem exists_common_generated_bound (p : Poly id m) (q : Poly id g) :
    ∃ U, Generated U ∧ (∀ n, m n ≤ U n) ∧ ∀ n, g n ≤ U n := by
  obtain ⟨U,M,cap⟩ := LengthPool.exists_generated_upper_bound (p.add q)
  exact ⟨U,M,fun n => (Nat.le_add_right _ _).trans (cap n),
    fun n => (Nat.le_add_left _ _).trans (cap n)⟩

/-- Bit binding implies string binding when an external schedule fixes
both the number of sessions and the initial public input. -/
theorem binding (ok : Public P) (single : CollapseBinding execution P)
    (p : Poly id m) (q : Poly id g) : Binding P m g := by
  obtain ⟨U,M,cap,input⟩ := exists_common_generated_bound p q
  intro A a
  obtain ⟨R,B,right,_,h⟩ := exists_bit_sender_for_all_inputs ok M A a
  apply negligible (StringCommitment.length_poly M) (fun n => gap P A n (g n))
    (fun n => (execution.openingTest P B n).signedGap P n) _ (single B)
  intro n
  rw [resize_gap P A n (g n) R right a]
  exact (h n).2 (g n) (input n) (m n) (cap n)

/-- In particular, the first call may receive the exact session count in
unary, even if the count cannot be generated from `n` alone. -/
theorem binding_with_public_length (ok : Public P) (single : CollapseBinding execution P)
    (p : Poly id m) : Binding P m m :=
  binding ok single p p

end
end OwfCommit.PublicLength
