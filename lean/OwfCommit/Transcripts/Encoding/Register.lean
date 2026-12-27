import OwfCommit.Transcripts.Encoding.Codec
import OwfCommit.Transcripts.Simulation.Log
import OwfCommit.Circuits.GateLists.BooleanClock
import OwfCommit.Arguments.Provers.FastBinary

/-!
# A bounded sequential transcript register

The register uses precisely B+2 classical bits. Its first bit records
overflow, and the other bits store the B-bit payload plus a delimiter.
An overflow persists and is reported as failure. Successful recovery
does not identify overflows or malformed inputs with the empty list.
-/
namespace OwfCommit.TranscriptBuffer
open TranscriptBridge
open CircuitBoolean.Clock (pad pad_length decode_pad)
open IndexedHashCircuitValid (sized of_sized)
open NPFastBinary (binary)
set_option maxHeartbeats 400000

abbrev Register (B : ℕ) := Fin (2^(B+2))

def bits {B : ℕ} (q : Register B) := List.ofFn ((binary (B+2)).symm q)

@[simp] theorem bits_length {B : ℕ} (q : Register B) : (bits q).length = B+2 := by
  simp [bits]

def load (B : ℕ) (s : Message) (h : s.length = B+2) : Register B :=
  binary (B+2) (sized s h)

@[simp] theorem bits_load (B : ℕ) (s : Message) (h : s.length = B+2) :
    bits (load B s h) = s := by
  rw [bits,load,Equiv.symm_apply_apply,of_sized]

theorem bits_injective (B : ℕ) : Function.Injective (bits (B := B)) :=
  fun _ _ h => (binary _).symm.injective (List.ofFn_injective h)

def overflow (B : ℕ) : Message := true :: pad B []
def ok (B : ℕ) (s : Message) : Message := false :: pad B s

def stash (B : ℕ) (s : Message) : Message :=
  if B < s.length then overflow B else ok B s

def append (B : ℕ) (s packet : Message) : Message :=
  if s.take 1 = [true] then overflow B else stash B (CircuitNP.decode s.tail ++ packet)

@[simp] theorem stash_length (B : ℕ) (s : Message) : (stash B s).length = B+2 := by
  unfold stash
  split <;> simp [ok,overflow]

@[simp] theorem append_length (B : ℕ) (s p : Message) : (append B s p).length = B+2 := by
  unfold append
  split <;> simp [overflow]

theorem append_stash (B : ℕ) (s p : Message) :
    append B (stash B s) p = stash B (s ++ p) := by
  by_cases h : B < s.length
  · have more : B < (s ++ p).length := by simp; omega
    simp only [stash,h,more,ite_true]
    rfl
  · rw [stash,ite_eq_right h,append]
    simp [ok,List.take_of_length_le (Nat.le_of_not_gt h)]

def start (B : ℕ) : Register B := load B (stash B []) (stash_length B [])

def update (B : ℕ) : Update (2^(B+2)) := fun e q =>
  load B (append B (bits q) (packet e)) (append_length ..)

/-- The exact contents after any list of events. This also specifies the
prefix where overflow first occurs and every later state. -/
theorem stored (B : ℕ) (es : List Event) :
    bits (feed (update B) (start B) es) = stash B (encode es) := by
  induction es using List.reverseRecOn with
  | nil => exact bits_load ..
  | append_singleton es e ih =>
    rw [feed_append,encode_append,encode_cons,encode_nil,List.append_nil]
    change bits (update B e (feed (update B) (start B) es)) = _
    rw [update,bits_load,ih,append_stash]

/-- Read the entire record, rejecting overflow and malformed packets. -/
def recover {B : ℕ} (q : Register B) : Option (List Event) :=
  if (bits q).take 1 = [true] then none else decode (CircuitNP.decode (bits q).tail)

theorem recover_feed (B : ℕ) (es : List Event) :
    recover (feed (update B) (start B) es) =
      if B < (encode es).length then none else some es := by
  rw [recover,stored,stash]
  split
  · simp [overflow]
  · rename_i h
    simp [ok,List.take_of_length_le (Nat.le_of_not_gt h)]

theorem recover_iff (B : ℕ) (es result : List Event) :
    recover (feed (update B) (start B) es) = some result ↔
      (encode es).length ≤ B ∧ result = es := by
  rw [recover_feed]
  by_cases h : B < (encode es).length
  · simp [h, Nat.not_le_of_gt h]
  · simp [h,Nat.le_of_not_gt h,eq_comm]

/-- Interface to the statistical simulation. The general `Log` interface
needs a total decoder. `recover` separately exposes its checked result. -/
def log (B : ℕ) : Log where
  width := 2^(B+2)
  initial := start B
  update := update B
  decode q := (recover q).getD []

theorem log_exact (B : ℕ) (es : List Event) (fit : (encode es).length ≤ B) :
    (log B).decode (feed (log B).update (log B).initial es) = es := by
  change (recover (feed (update B) (start B) es)).getD [] = _
  rw [(recover_iff B es es).mpr ⟨fit,rfl⟩]
  rfl

end OwfCommit.TranscriptBuffer
