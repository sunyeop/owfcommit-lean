import OwfCommit.Transcripts.Simulation.TerminalFields
import OwfCommit.Transcripts.Simulation.TerminalSequence
import OwfCommit.Machines.WordAlgorithms.Total
import OwfCommit.Circuits.GateLists.BooleanLayout

/-!
# A total polynomial terminal packet converter

Correctness holds on every well-indexed terminal query, with arbitrary
messages and register input. The total extension runs with a clock in
the actual byte-string length. It is not a validator for malformed inputs.
-/
namespace OwfCommit.TranscriptBridge.Terminal
open TranscriptBuffer
open AdaptiveVerifierQuery (Query)
open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmFlush (fits_of_computes)
set_option maxHeartbeats 460000
set_option backward.isDefEq.respectTransparency false

def Spec (f : Message → Message) : Prop :=
  ∀ q : Query, Final q → f q.encode = encode (read q)

theorem converter : ∃ f, Computes List.length id f ∧ Spec f := by
  let X := {q : Query // Final q}
  let u := fun q : X => q.val.encode
  let r := fun q : X => (u q).length
  have F : Fits r u := self r
  have C := Code.convert (q := fun x : X => x.val) F (identity r u) (fun x => x.property)
  obtain ⟨M,run⟩ := WordAlgorithmRelease.machine C (fits_of_computes C F)
  let f := fun w : Message => WordAlgorithmTotal.output (M.run w.length w)
  have G : Fits List.length (id : Message → Message) := self _
  have uniform : Computes List.length id f :=
    (WordAlgorithmTotal.machine G M (identity _ _) (WordAlgorithmLength.length G)).2.1
  refine ⟨f,uniform,?_⟩
  intro q h
  obtain ⟨z,ran,eq⟩ := run ⟨q,h⟩
  change M.run q.encode.length q.encode = some z at ran
  change WordAlgorithmTotal.output (M.run q.encode.length q.encode) = _
  rw [ran]
  exact eq

theorem direct : ∃ f, CircuitBoolean.Direct f ∧ Spec f := by
  obtain ⟨f,c,h⟩ := converter
  exact ⟨f,(CircuitBoolean.of_computes c).direct,h⟩

theorem append_twice (B : ℕ) (s u v : Message) :
    append B (append B s u) v = append B s (u ++ v) := by
  by_cases h : s.take 1 = [true]
  · have step (p : Message) : append B s p = overflow B := by simp [append,h]
    rw [step,step]
    rfl
  · have step (p : Message) : append B s p = stash B (CircuitNP.decode s.tail ++ p) := by
      simp [append,h]
    rw [step,step,append_stash,List.append_assoc]

theorem block (B : ℕ) (es : List Event) (ne : es ≠ []) (a : Register B) :
    bits (feed (update B) a es) = append B (bits a) (encode es) := by
  induction es generalizing a with
  | nil => contradiction
  | cons e es ih =>
    change bits (feed (update B) (update B e a) es) = _
    have head : bits (update B e a) = append B (bits a) (packet e) := bits_load ..
    cases es with
    | nil => rw [encode_cons,encode_nil,List.append_nil]; exact head
    | cons e' es => rw [ih (List.cons_ne_nil _ _),encode_cons e,head,append_twice]

theorem read_ne_nil (q : Query) (h : Final q) : read q ≠ [] := by
  unfold read
  rcases h.2 with e | ⟨w,e⟩
  · rw [e,events]
    split <;> simp
  · rw [e,events]
    simp

def writeBlock (f : Message → Message) (B : ℕ) : Write (2^(B+2)) :=
  fun w a => load B (append B (bits a) (f w)) (append_length ..)

theorem handles_write {f : Message → Message} (ok : Spec f) (B : ℕ) :
    Handles (update B) (writeBlock f B) := by
  intro q h a
  apply bits_injective B
  rw [writeBlock,bits_load,ok q h,block B _ (read_ne_nil q h)]

end OwfCommit.TranscriptBridge.Terminal
