import OwfCommit.Circuits.Transcript.SlotsEvent

/-!
# Reading an arbitrary register with the bounded indexed processor

An initial overflow reply forces overflow at every index. This permits
an unconditional bounded scan, including the case of zero capacity.
-/
namespace OwfCommit.TranscriptCircuit

open TranscriptBridge (Event)
open TranscriptBuffer (Processor Register bits readAnswer inspect encode encode_cons query
  operate_request request_length)
open TranscriptBuffer.Program (inspect_word)
open WordAlgorithmCalc (Fits Computes)
open WordAlgorithmJoin (digits)
open WordAlgorithmLoop (Range)
open WordAlgorithmTable (table)
open GateArithmeticTable (room index lift)
open WordAlgorithmPair (tail)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable (H : Processor)

theorem read_total (B : ℕ) (q : Register B) (i : ℕ) :
    H.read B q i = readAnswer B (inspect B (bits q) (min i (B+1))) := by
  rw [Processor.read,H.run_exact B (query B q i) (request_length ..),query,
    operate_request,ite_eq_left rfl,List.length_replicate,min_eq_right (min_le_right i (B+1))]

theorem read_none_iff (B : ℕ) (q : Register B) (i : ℕ) :
    H.read B q i = none ↔ (bits q).take 1 = [true] := by
  rw [read_total]
  simp only [inspect]
  split
  · rename_i h
    simp [h,readAnswer]
  · rename_i h
    split <;> simp [h,readAnswer]

theorem decode_scan (B : ℕ) (q : Register B) :
    (H.log B).decode q = (List.range B).filterMap fun i => (H.read B q i).join := by
  change (H.readAll B q).getD [] = _
  rw [Processor.readAll]
  cases e : H.read B q 0 with
  | none =>
    have bad (i : ℕ) := (read_none_iff H B q i).mpr ((read_none_iff H B q 0).mp e)
    simp [bad]
  | some => rfl

private theorem encode_filter {ι : Type} (l : List ι) (f : ι → Option Event) :
    encode (l.filterMap f) = l.flatMap fun i => encode (f i).toList := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.filterMap_cons,List.flatMap_cons]
    cases f i <;> simp [encode_cons,ih]

theorem encode_scan (B : ℕ) (q : Register B) :
    encode ((H.log B).decode q) = (List.finRange B).flatMap fun i =>
      answerWord B (inspect B (bits q) i.val) := by
  have e : (List.finRange B).map Fin.val = List.range B := by
    apply List.ext_getElem <;> simp
  rw [decode_scan,← e,List.filterMap_map,encode_filter]
  apply congrArg (fun f => (List.finRange B).flatMap f)
  funext i
  simp only [Function.comp_apply,answerWord,read_total,
    min_eq_left (Nat.le_trans i.isLt.le (Nat.le_succ B))]

variable {X : Type} {r B : X → ℕ} {u : X → Message} {q : ∀ x, Register (B x)}

/-- The total indexed decoder on any register, with no validity witness
and no assumption that it arose from an honest or simulated execution. -/
theorem register_decode_computes (F : Fits r u) (D : Computes r u (digits B))
    (Q : Computes r u (fun x => bits (q x))) :
    Computes r u (fun x => encode ((H.log (B x)).decode (q x))) := by
  let f := fun x (i : Fin (B x)) => answerWord (B x) (inspect (B x) (bits (q x)) i.val)
  have T := room F D
  have L := lift F D D
  have A := (tail T).seq (Q.restrict (fun i : Range B => i.1))
  have I := inspect_word T L A (index F D)
  exact (table (f := f) F D (answerWord_computes T L I)).output
    fun x => (encode_scan H (B x) (q x)).symm

end OwfCommit.TranscriptCircuit
