import OwfCommit.Protocol.Traffic.CompactOpening
import OwfCommit.Binding.NativePreparedCommitment

/-! Program translation precedes the experiments and keeps the program index
fixed across security lengths. The honest compact run stores the compressed
public history between exchanges. -/
namespace OwfCommit.CompactPrograms
open NativeSenderOpening CompactOpening
open scoped ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {H : ℕ → Type} (E : ∀ n, Codec (H n)) (P : BitProtocol)

def honest (n : ℕ) (b : Bool) (s : Bits (P.senderCoins n)) (r : Bits (P.receiverCoins n)) : H n :=
  Nat.iterate (fun h =>
    let t := (E n).unpack h
    let m := P.send n b s t
    (E n).pack (t ++ [(m,P.reply n r t m)])) (P.rounds n) ((E n).pack [])

theorem honest_wire (n : ℕ) (b : Bool) (s : Bits (P.senderCoins n)) (r : Bits (P.receiverCoins n)) :
    honest E P n b s r = (E n).pack (P.honestTranscript n b s r) := by
  let step (t : Transcript) := let m := P.send n b s t; t ++ [(m,P.reply n r t m)]
  let advance (h : H n) := (E n).pack (step ((E n).unpack h))
  have iterate (k : ℕ) : advance^[k] ((E n).pack []) = (E n).pack (step^[k] []) := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [Function.iterate_succ_apply',ih,advance,(E n).unpack_pack]
  exact iterate (P.rounds n)

def Correct : Prop := ∀ n b s r, let t := (E n).unpack (honest E P n b s r)
  P.verify n t b (P.openBit n b s t) = true

theorem correct_iff : Correct E P ↔ PerfectlyCorrect P := by
  simp only [Correct,honest_wire,Codec.unpack_pack,PerfectlyCorrect]

structure Programs (H : ℕ → Type) where
  Program : Type
  sender : BitProtocol → Program → (n : ℕ) → Sender (H n)

def padded (A : Programs H) : Interpreter where
  Program := A.Program
  circuit Q u n := toWire (E n) (A.sender Q u n)

def compact (J : Interpreter) : Programs H where
  Program := J.Program
  sender Q u n := ofWire (E n) (J.circuit Q u n)

@[simp] theorem padded_compact (J : Interpreter) : padded E (compact E J) = J := by
  cases J
  simp [padded,compact]

def Binding (A : Programs H) (live : ℕ → Transcript → Bool) : Prop := ∀ u : A.Program,
  Negligible (fun n => ENNReal.ofReal |gap (E n) (A.sender P u n) P n (live n)|)

theorem binding_padded (A : Programs H) (efficient : BitProtocol → Prop) (live : BitProtocol → ℕ → Transcript → Bool) :
    Binding E P A (live P) ↔ CollapseBinding ((padded E A).semantics efficient live).execution P := by
  unfold Binding CollapseBinding
  simp only [gap_wire]
  rfl

theorem binding_compact (J : Interpreter) (efficient : BitProtocol → Prop) (live : BitProtocol → ℕ → Transcript → Bool) :
    Binding E P (compact E J) (live P) ↔ CollapseBinding (J.semantics efficient live).execution P := by
  rw [binding_padded E P _ efficient live,padded_compact]

end
end OwfCommit.CompactPrograms
