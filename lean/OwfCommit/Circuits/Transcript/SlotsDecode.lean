import OwfCommit.Circuits.Transcript.SlotsRead
import OwfCommit.Circuits.Transcript.SlotsScan
import OwfCommit.Circuits.Transcript.ReplayExpansion
import OwfCommit.Arguments.Implementation.Count

/-!
# Uniform decoding of every active slot in order

The outer loop reads precisely the log-squared number of logical slots.
The inner loop runs the full indexed decoder. No promise on the physical
label or the history of the bank is needed.
-/
namespace OwfCommit.TranscriptCircuit

open SequentialSoundness (logSquaredRounds)
open FiniteGateSet (basis)
open TranscriptBridge (Event)
open TranscriptBuffer (Processor encode encode_append)
open WordAlgorithmCalc (Fits Computes)
open WordAlgorithmJoin (digits)
open WordAlgorithmLoop (Range)
open WordAlgorithmTable (table)
open GateArithmeticTable (room index lift)
open WordAlgorithmPair (tail)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

private theorem encode_many {ι : Type} (l : List ι) (f : ι → List Event) :
    encode (l.flatMap f) = l.flatMap fun i => encode (f i) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.flatMap_cons,List.flatMap_cons,encode_append,ih]

variable {X : Type} {r n B : X → ℕ} {u : X → Message}
  {a : ∀ x, Fin (2^((n x+1)^2*(B x+2)))}

theorem slots_collect_computes (H : Processor) (F : Fits r u) (N : Computes r u (digits n))
    (D : Computes r u (digits B))
    (A : Computes r u (fun x => List.ofFn ((basis _).symm (a x)))) :
    Computes r u (fun x => encode ((slots (B x) (n x)).collect (H.log (B x)).decode
      (List.finRange (logSquaredRounds (n x))) (a x))) := by
  let k := fun x => logSquaredRounds (n x)
  let q := fun (i : Range k) => (slots (B i.1) (n i.1)).get i.2 (a i.1)
  let f := fun x i => encode ((H.log (B x)).decode ((slots (B x) (n x)).get i (a x)))
  have K := ArgumentImplementationCount.rounds F N
  have R := room F K
  have L := lift F K D
  have W := (tail R).seq (A.restrict (fun i : Range k => i.1))
  have Q := slots_get_computes (n := fun i : Range k => n i.1) (i := fun i => i.2)
    (a := fun i => a i.1) R L (index F K) W
  have T := register_decode_computes H (q := q) R L Q
  apply (table (f := f) F K T).output
  intro x
  rw [SlotBank.collect,encode_many]

end
end OwfCommit.TranscriptCircuit
