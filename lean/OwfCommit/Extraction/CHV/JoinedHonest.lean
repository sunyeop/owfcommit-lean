import OwfCommit.Extraction.CHV.SetupBound
import OwfCommit.Extraction.CHV.PublicHonest

/-! Honest rows of exactly the sender used for ideal extraction. The
preparation label stays private throughout the honest prefix as well. -/
namespace OwfCommit.CHVJoinedHonest
open ClassicalInteraction InteractiveHashing Matrix CHVSetupBound CHVBlockwise
open HeavyParentInstrument CHVGlobalPadding
open scoped Classical
noncomputable section
attribute [local instance] nodeFintype
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} (S : Sender d) (k p : ℕ) (T : Transcript → Operator d)

def effect : ℕ → Transcript → Operator d
  | 0, H => T H
  | m+1, H => ∑ h : Bits (k+m), ((PMF.uniformOfFintype (Bits (k+m))) h).toReal •
      ∑ b : Bool, CHVPublicSchedule.pullback
        (S.read H b * S.gate H (encodeRow (p+H.length) h)) (effect m (CHVPublicHonest.appendRow p H h b))

theorem effect_zero (m : ℕ) (H : Transcript) : effect S k p (fun _ => 0) m H = 0 := by
  induction m generalizing H with
  | zero => rfl
  | succ m ih => simp [effect,ih,CHVPublicSchedule.pullback]

variable {A : Type} [Fintype A] [DecidableEq A] {dim : A → ℕ} {total : ℕ}
  (index : Fin total ≃ Σ i, Fin (dim i)) (senders : ∀ i, Sender (dim i))

theorem effect_directSum (tests : Transcript → ∀ i, Operator (dim i)) (m : ℕ) (H : Transcript) :
    effect (Sender.directSum index senders) k p (fun t => join index (tests t)) m H =
    join index (fun i => effect (senders i) k p (fun t => tests t i) m H) := by
  induction m generalizing H with
  | zero => rfl
  | succ m ih =>
    simp only [effect, ih]
    simp only [Sender.directSum, CHVPublicSchedule.pullback, join_sum, join_smul,
      join_mul, join_adjoint]

open private OwfCommit.CHVPaddedRead.represent OwfCommit.CHVPaddedRead.represent_mul from OwfCommit.Extraction.CHV.PaddedRead
open private OwfCommit.CHVSetupBound.repr_sum OwfCommit.CHVSetupBound.repr_pullback from OwfCommit.Extraction.CHV.SetupBound

variable {Q : Type} (P : (pos w : ℕ) → Q → Bits w → Program (Option (Bool × Q)) d)
  {r k p : ℕ} {q : Q}
local notation "G" => Global P r k p q
local notation "repr" => OwfCommit.CHVPaddedRead.represent P (r := r) (k := k) (p := p) (q := q)
local notation "pub" => publicSender P (r := r) (k := k) (p := p) (q := q)

theorem public_effect (test : PublicTranscript r k × Q → Operator d) (m : ℕ) (H : Transcript) :
    effect pub k p (fun t => repr (CHVHistoryEffect.terminal P test t)) m H =
    repr (CHVPublicHonest.effect P test m H) := by
  have smul (w : ℝ) (E : Matrix G G ℂ) : w • repr E = repr (w • E) := rfl
  induction m generalizing H with
  | zero => rfl
  | succ m ih =>
    simp only [effect,CHVPublicHonest.effect,ih]
    simp only [publicSender,CHVPublicHonest.rowKraus,
      ← OwfCommit.CHVPaddedRead.represent_mul,OwfCommit.CHVSetupBound.repr_pullback,
      OwfCommit.CHVSetupBound.repr_sum,smul]

end
end OwfCommit.CHVJoinedHonest
