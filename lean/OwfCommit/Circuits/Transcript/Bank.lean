import OwfCommit.Transcripts.Simulation.TerminalPort

/-!
# One initially empty transcript slot per round

Only writes at an empty current slot are specified. Earlier slots are
immutable, and all unused slots remain empty. No assumption on the
write rule at malformed packets or previously occupied slots is needed.
-/
namespace OwfCommit.TranscriptCircuit
open TranscriptBuffer (Register start update)
open TranscriptBridge (feed)
open TranscriptBridge.Terminal (Final Write read)
open AdaptiveVerifierQuery (Query)

structure SlotBank (ι : Type) (M B : ℕ) where
  blank : Fin M
  get : ι → Fin M → Register B
  put : ι → Register B → Fin M → Fin M
  get_blank : ∀ i, get i blank = start B
  get_put : ∀ i v a, get i (put i v a) = v
  put_get : ∀ i a, put i (get i a) a = a
  put_put : ∀ i u v a, put i v (put i u a) = put i v a
  other : ∀ i j v a, i ≠ j → get j (put i v a) = get j a

def Stores {ι : Type} {M B : ℕ} (s : SlotBank ι M B) (i : ι) (L : ℕ) (w : Write M) : Prop :=
  ∀ q : Query, Final q → q.encode.length ≤ L → ∀ a, s.get i a = start B →
    w q.encode a = s.put i (feed (update B) (start B) (read q)) a

end OwfCommit.TranscriptCircuit
