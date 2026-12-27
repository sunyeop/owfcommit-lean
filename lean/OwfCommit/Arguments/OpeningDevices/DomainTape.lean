import OwfCommit.Arguments.OpeningDevices.Cover
import OwfCommit.Extraction.HonestSuffix.Tape
import OwfCommit.Machines.WordAlgorithms.History
import OwfCommit.Machines.WordAlgorithms.Bit
import OwfCommit.Circuits.Arithmetic.Table

/-! Read a public triangular tape as a transcript, using its row offsets. -/
namespace OwfCommit.OpeningDeviceDomainTape

open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin WordAlgorithmMul
open TargetReductionSchedule (Num)
open ResponseSamplerData (Access Serves)
open TargetReductionEnvelope (extend)
open RecorderControllerBudget (Budget)
open OpeningDevice (cover cover_budget)
open ClassicalInteraction InteractiveHashing
open WordAlgorithmHistory (History fromList)
open WordAlgorithmSlice (take drop)
open WordAlgorithmSub (minus)
open WordAlgorithmSum (sum numEq)
open WordAlgorithmRelease (literal)
open WordAlgorithmTable (Given)
open GateArithmeticTable (index lift room)
open GateArithmeticPacket (cat)
open HonestSuffixTape (pack)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false

def offset (m w i : ℕ) := ∑ j : Fin i, (w + (m-(j.val+1)) + 1)

theorem advance (m w i : ℕ) :
    offset (m+1) w (i+1) = w + m + 1 + offset m w i := by
  rw [offset,Fin.sum_univ_succ,offset]
  simp only [Fin.val_zero,Fin.val_succ,Nat.zero_add,Nat.sub_zero,Nat.succ_sub_succ_eq_sub]

theorem length {m w : ℕ} (t : PublicTranscript m w) (k : ℕ) :
    (encodeFrom k t).length = m := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    change (Bits (w+m) × Bool) × PublicTranscript m w at t
    rcases t with ⟨⟨a,c⟩,t⟩
    rw [encodeFrom,List.length_cons,ih]

def row (m w k i : ℕ) (v : Word) : Word × Word :=
  let tail := v.drop (offset m w i)
  let bits := w+(m-(i+1))
  ((tail.drop bits).take 1,List.replicate (k+i) false ++ true :: tail.take bits)

theorem read {m w : ℕ} (t : PublicTranscript m w) (k i : ℕ) (hi : i < m) :
    (encodeFrom k t)[i]? = some (row m w k i (pack t)) := by
  induction m generalizing k i with
  | zero => omega
  | succ m ih =>
    change (Bits (w+m) × Bool) × PublicTranscript m w at t
    rcases t with ⟨⟨a,c⟩,t⟩
    cases i with
    | zero =>
      simp [encodeFrom,row,offset,encodeRow,pack,List.take_left' List.length_ofFn,
        List.drop_left' List.length_ofFn]
    | succ i =>
      have rest : (pack (m := m+1) (w := w) ((a,c),t)).drop (offset (m+1) w (i+1)) =
          (pack t).drop (offset m w i) := by
        rw [pack,advance,← List.drop_drop]
        rw [show w+m+1 = (List.ofFn a).length+1 by rw [List.length_ofFn],
          ← List.drop_drop,List.drop_left]
        rfl
      rw [encodeFrom,List.getElem?_cons_succ,ih t (k+1) i (by omega)]
      simp only [row,rest,Nat.succ_sub_succ_eq_sub]
      rw [show k+1+i = k+(i+1) by omega]

theorem entry {m w : ℕ} (t : PublicTranscript m w) (i : Fin (encodeFrom 0 t).length) :
    (encodeFrom 0 t).get i = row m w 0 i.val (pack t) := by
  apply Option.some.inj
  exact (List.getElem?_eq_getElem i.isLt).symm.trans (read t 0 _ (lt_of_lt_of_eq i.isLt (length t 0)))

variable {X : Type} {r m w i : X → ℕ} {u : X → Word}

theorem offset_code (H : Fits r u) (M : Num r u m) (W : Num r u w) (I : Num r u i) :
    Num r u (fun x => offset (m x) (w x) (i x)) := by
  have A := room H I
  let one := number A 1
  exact WordAlgorithmSum.sum H I (f := fun x j => w x + (m x-(j.val+1)) + 1)
    (plus A (plus A (lift H I W) (minus A (lift H I M) (plus A (index H I) one))) one)

theorem history (t : ∀ x, PublicTranscript (m x) (w x)) (H : Fits r u)
    (M : Num r u m) (W : Num r u w) (T : Computes r u (fun x => pack (t x))) :
    History r u (fun x => encodeFrom 0 (t x)) := by
  have N := numEq M (fun x => (length (t x) 0).symm)
  have A := room H N
  have J := index H N
  have M' := lift H N M
  have W' := lift H N W
  have B := WordAlgorithmPair.tail A
  have O := offset_code A M' W' J
  have V := drop A (B.seq (T.restrict (fun z : WordAlgorithmLoop.Range (fun x => (encodeFrom 0 (t x)).length) => z.1))) O
  have K := plus A W' (minus A M' (plus A J (number A 1)))
  apply fromList H N
  · apply (take A (drop A V K) (number A 1)).output
    intro z
    exact congrArg Prod.fst (entry (t z.1) z.2).symm
  · apply (cat A (WordAlgorithmBit.uniformBits A J false)
      (cat A (literal A [true]) (take A V K))).output
    intro z
    apply Eq.trans _ (congrArg Prod.snd (entry (t z.1) z.2).symm)
    simp [row]

end
end OwfCommit.OpeningDeviceDomainTape
