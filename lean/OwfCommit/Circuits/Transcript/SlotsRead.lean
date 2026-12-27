import OwfCommit.Circuits.Transcript.Slots
import OwfCommit.Circuits.Transcript.MaskWord
import OwfCommit.Protocol.HonestImplementation.Blocks

/-!
# Uniform access to the physical transcript bank

The reader slices the chosen word and reverses the fixed translation
by the initial register. The slice is valid also for inputs that could
never have arisen by recording an execution.
-/
namespace OwfCommit.TranscriptCircuit

open SequentialSoundness (logSquaredRounds)
open FiniteGateSet (basis)
open TranscriptBridge.Terminal (Writer Final read)
open AdaptiveVerifierQuery (Query)
open TranscriptBuffer (Register bits start recover recover_feed encode)
open WordAlgorithmCalc (Computes Fits)
open WordAlgorithmJoin (digits plus number)
open WordAlgorithmBit (xorWords)
open CircuitOracle (addBits)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

theorem slots_recover (W : Writer) (B n : ℕ) (i : Fin (logSquaredRounds n))
    (q : Query) (final : Final q) (fit : q.encode.length ≤ B)
    (a : Fin (2^((n+1)^2*(B+2)))) (empty : (slots B n).get i a = start B) :
    recover ((slots B n).get i (addBits (mask W B n i q.encode) a)) =
      if B < (encode (read q)).length then none else some (read q) := by
  rw [mask_put W B n i q.encode a empty,(slots B n).get_put,W.step_final final fit,recover_feed]

variable {X : Type} {r B n : X → ℕ} {u : X → Message}
  {a : ∀ x, Fin (2^((n x+1)^2*(B x+2)))} {i : ∀ x, Fin (logSquaredRounds (n x))}

theorem slots_get_computes (F : Fits r u) (D : Computes r u (digits B))
    (J : Computes r u (digits fun x => (i x).val))
    (A : Computes r u (fun x => List.ofFn ((basis _).symm (a x)))) :
    Computes r u (fun x => bits ((slots (B x) (n x)).get (i x) (a x))) := by
  let v := fun x (j : Fin (B x+2)) => (basis _).symm (a x) (finProdFinEquiv (slotIndex (i x),j))
  have V : Computes r u (fun x => List.ofFn (v x)) :=
    HonestImplementationBlocks.block (m := fun x => (n x+1)^2) (k := fun x => B x+2)
      (z := fun x => (basis _).symm (a x)) (i := fun x => slotIndex (i x))
      F A (plus F D (number F 2)) J
  have T := xorWords (n := fun x => B x+2) (f := v)
    (g := fun x => (basis _).symm (start (B x))) F V (start_computes F D)
  apply T.output
  intro x
  rw [slots_get,slotDecode,bits]
  change _ = List.ofFn ((basis _).symm ((basis _) _))
  rw [Equiv.symm_apply_apply]
  rfl

end
end OwfCommit.TranscriptCircuit
