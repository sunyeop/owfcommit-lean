import OwfCommit.Hashing.TargetReduction.Envelope
import OwfCommit.Extraction.ChoiceCircuit.Codec
import OwfCommit.Extraction.HonestSuffix.Tape

/-! Public choices and ordered transcripts extend the controller input
without increasing its polynomial scale. Both components can be
recovered separately and reassembled after any change of input. -/
namespace OwfCommit.QuerySuffixPack

open ClassicalInteraction InteractiveHashing
open StackProgramCode (Word)
open StackProgramUnary (ones)
open WordAlgorithmCalc WordAlgorithmJoin WordAlgorithmMul
open WordAlgorithmSequence (serial serial_size total_ofFn cost)
open WordAlgorithmPair (pack_len)
open TargetReductionSchedule (Num)
open ResponseSamplerData (Access)
open TargetReductionEnvelope (extend)
open ChoiceCircuitCodec (save cells)
open HonestSuffixTape (pack width)
open NativeIHSource (Choice)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false

def budget (T padded : ℕ) := T+T+padded+T*(2*padded+2)+4

theorem choice_length {T sites padded : ℕ} (p : Choice T sites padded) :
    (save p).length ≤ budget T padded := by
  have table : (serial ones (cells p.tape)).length ≤ T*(2*padded+2)+1 := by
    rw [serial_size,cells,total_ofFn]
    apply Nat.add_le_add_right
    calc
      _ ≤ ∑ _ : Fin T, (2*padded+2) := Finset.sum_le_sum (fun i _ => by
        simp only [cost,ones,List.length_replicate]
        have := (p.tape i).isLt
        omega)
      _ = T*(2*padded+2) := by simp
  rw [save,pack_len,pack_len,pack_len]
  unfold budget
  have a := p.slots.1.isLt
  have b := p.slots.2.isLt
  have c := p.source.isLt
  omega

theorem tape_length (m w : ℕ) : width m w ≤ m*(w+m) := by
  induction m with
  | zero => simp [width]
  | succ m ih =>
    rw [width,Nat.succ_mul,Nat.add_comm (m*_)]
    exact Nat.add_le_add le_rfl (ih.trans (Nat.mul_le_mul_left _ (Nat.le_succ _)))

variable {X : Type} {r T sites padded m w : X → ℕ} {u : X → Word}

structure Query (T sites padded m w : X → ℕ) where
  x : X
  pick : Choice (T x) (sites x) (padded x)
  tape : PublicTranscript (m x) (w x)

abbrev scale (r : X → ℕ) (y : Query T sites padded m w) := r y.x

structure Packed (r : X → ℕ) (u : X → Word) (v : Query T sites padded m w → Word) : Prop where
  base : Access r u (scale r) v Query.x
  pick : Computes (scale r) v (fun y => save y.pick)
  tape : Computes (scale r) v (fun y => pack y.tape)
  access : ∀ {Y : Type} {s : Y → ℕ} {w' : Y → Word} (a : Y → Query T sites padded m w),
    Access r u s w' (fun i => (a i).x) →
    Computes s w' (fun i => save (a i).pick) → Computes s w' (fun i => pack (a i).tape) →
    Access (scale r) v s w' a

theorem Query.pack (H : Fits r u) (R : Num r u r)
    (N : Num r u T) (B : Num r u padded) (M : Num r u m) (W : Num r u w) :
    ∃ v : Query T sites padded m w → Word, Packed r u v := by
  have cap : Num r u (fun x => budget (T x) (padded x)) := by
    have two := number H 2
    exact plus H (plus H (plus H (plus H N N) B)
      (times H N (plus H (times H two B) two))) (number H 4)
  let x : Query T sites padded m w → X := Query.x
  obtain ⟨v,fit,P,A,f⟩ := extend x (fun y => save y.pick) H R cap (fun y => choice_length y.pick)
  have L := times H M (plus H W M)
  obtain ⟨v',_,D,A',g⟩ := extend id
    (fun y : Query T sites padded m w => HonestSuffixTape.pack y.tape)
    fit (A.get R) (A.get L) (by
      intro y
      rw [HonestSuffixTape.size]
      exact tape_length _ _)
  refine ⟨v',A.trans A',A'.get P,D,?_⟩
  intro Y s w' a U E F
  exact g a (f a U E) F

end
end OwfCommit.QuerySuffixPack
