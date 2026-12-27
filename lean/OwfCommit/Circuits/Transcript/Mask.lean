import OwfCommit.Circuits.Transcript.MaskWord
import OwfCommit.Circuits.Transcript.SlotsBase

/-!
# Uniform masks for the terminal invocation of a round

The mask uses the round index on the input tape. Its length does not
depend on the phase. Reply and challenge calls perform no update. Both
the delivery and abort arms use the same bounded terminal writer.
-/
namespace OwfCommit.TranscriptCircuit

open SequentialSoundness (logSquaredRounds)
open TranscriptBridge.Terminal (Writer Final)
open AdaptiveVerifierQuery (Query)
open WordAlgorithmCalc (Fits Computes)
open WordAlgorithmJoin (digits plus number)
open WordAlgorithmMul (times power)
open WordAlgorithmSub (minus)
open WordAlgorithmBit (uniformBits byBit)
open GateArithmeticPacket (cat)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 2400

def terminalMask (W : Writer) (B : ℕ) (q : Query) : Bits ((q.round.n+1)^2*(B+2)) :=
  match q.phase with
  | .deliver _ | .abort => mask W B q.round.n q.round.i q.encode
  | .reply .. | .challenge => fun _ => false

theorem terminalMask_eq (W : Writer) (B : ℕ) (q : Query) :
    terminalMask W B q =
      if terminalFlag q.phase then mask W B q.round.n q.round.i q.encode else fun _ => false := by
  unfold terminalMask
  cases q.phase <;> rfl

theorem terminalMask_final (W : Writer) (B : ℕ) {q : Query} (h : Final q) :
    terminalMask W B q = mask W B q.round.n q.round.i q.encode := by
  rcases h.2 with e | ⟨_,e⟩ <;> rw [terminalMask,e]

variable {X : Type} {r B n : X → ℕ} {u z : X → Message}
  {i : ∀ x, Fin (logSquaredRounds (n x))} {Q : X → Query}

theorem mask_width_computes (F : Fits r u) (N : Computes r u (digits n))
    (D : Computes r u (digits B)) :
    Computes r u (digits fun x => (n x+1)^2*(B x+2)) :=
  times F (power F (plus F N (number F 1)) 2) (plus F D (number F 2))

theorem raw_mask_computes (W : Writer) (F : Fits r u) (N : Computes r u (digits n))
    (J : Computes r u (digits fun x => (i x).val)) (Z : Computes r u z)
    (D : Computes r u (digits B)) :
    Computes r u (fun x => List.ofFn (mask W (B x) (n x) (i x) (z x))) := by
  have block := plus F D (number F 2)
  have count := power F (plus F N (number F 1)) 2
  have rest := minus F count (plus F J (number F 1))
  have before := uniformBits F (times F J block) false
  have after := uniformBits F (times F rest block) false
  have payload := slot_xor_computes W F Z D
  exact (cat F (cat F before payload) after).output fun _ => (mask_list ..).symm

theorem mask_computes (W : Writer) (F : Fits r u)
    (N : Computes r u (digits fun x => (Q x).round.n))
    (J : Computes r u (digits fun x => (Q x).round.i.val))
    (Z : Computes r u (fun x => (Q x).encode)) (D : Computes r u (digits B)) :
    Computes r u (fun x => List.ofFn
      (mask W (B x) (Q x).round.n (Q x).round.i (Q x).encode)) :=
  raw_mask_computes W (i := fun x => (Q x).round.i) F N J Z D

theorem terminal_mask_computes (W : Writer) (F : Fits r u)
    (N : Computes r u (digits fun x => (Q x).round.n))
    (J : Computes r u (digits fun x => (Q x).round.i.val))
    (Z : Computes r u (fun x => (Q x).encode)) (D : Computes r u (digits B)) :
    Computes r u (fun x => List.ofFn (terminalMask W (B x) (Q x))) := by
  have yes := mask_computes W (Q := Q) F N J Z D
  have no := uniformBits F (mask_width_computes F N D) false
  apply (byBit F (terminal_flag_computes (Q := Q) F Z) yes no).output
  intro x
  rw [terminalMask_eq]
  split
  · rfl
  · exact (List.ofFn_const _ false).symm

end
end OwfCommit.TranscriptCircuit
