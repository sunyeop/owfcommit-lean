import OwfCommit.Transcripts.Encoding.Uniform

/-!
# Running all bounded transcript operations on one NAND layout

The stored state is precisely the B+2 output bits of the write operation.
Reading at most B positions and probing for overflow once recovers the whole
list. No proof of a successful previous operation is supplied to the gates.
-/
namespace OwfCommit.TranscriptBuffer
open TranscriptBridge
open CircuitBoolean (Layout)
open StackProgramUnary (ones)
open StackProgramCompose (Outputs)
open UniformWordMachine (Machine)
set_option maxHeartbeats 400000

/-- The uniformity input is just the length. The same finite generator
works across all capacities and sequences of online reads and writes. -/
structure Processor where
  layout : ∀ n, Layout n
  generator : Machine
  emits : ∀ n, Outputs generator n (ones n) (layout n).encode
  correct : ∀ w : Message, CircuitNP.decode ((layout w.length).run w) = operate w

theorem processor : Nonempty Processor := by
  obtain ⟨L,M,emit,h⟩ := direct
  exact ⟨L,M,emit,h⟩

namespace Processor
variable (H : Processor)

def run (B : ℕ) (w : Message) : Message :=
  CircuitNP.decode ((H.layout (arity B)).run w)

theorem run_exact (B : ℕ) (w : Message) (h : w.length = arity B) :
    H.run B w = operate w := by
  unfold run
  rw [← h]
  exact H.correct w

theorem run_write (B : ℕ) (q : Register B) (e : Event) :
    H.run B (write B q e) = bits (update B e q) :=
  (H.run_exact _ _ (request_length ..)).trans (operate_write B q e)

def step (B : ℕ) : Update (2^(B+2)) := fun e q =>
  load B (H.run B (write B q e)) (by rw [H.run_write,bits_length])

theorem step_eq (B : ℕ) : H.step B = update B := by
  funext e q
  apply bits_injective B
  rw [step,bits_load,H.run_write]

def execute (B : ℕ) (es : List Event) : Register B := feed (H.step B) (start B) es

theorem execute_eq (B : ℕ) (es : List Event) :
    H.execute B es = feed (update B) (start B) es := by rw [execute,step_eq]

theorem contents (B : ℕ) (es : List Event) :
    bits (H.execute B es) = stash B (encode es) := by rw [execute_eq,stored]

def read (B : ℕ) (q : Register B) (i : ℕ) : Option (Option Event) :=
  readAnswer B (H.run B (query B q i))

theorem read_exact (B : ℕ) (es : List Event) (i : ℕ) :
    H.read B (H.execute B es) i =
      if B < (encode es).length then none else some es[i]? := by
  rw [read,execute_eq,H.run_exact B (query B (feed (update B) (start B) es) i)
    (request_length ..),query_result]

/-- Probe for overflow even for the zero-capacity buffer. Return events
in the order reported by the indexed readout. -/
def readAll (B : ℕ) (q : Register B) : Option (List Event) :=
  match H.read B q 0 with
  | none => none
  | some _ => some ((List.range B).filterMap fun i => (H.read B q i).join)

private theorem assemble (es : List Event) (B : ℕ) (fit : es.length ≤ B) :
    ((List.range B).filterMap fun i => es[i]?) = es := by
  induction B generalizing es with
  | zero =>
    have eq := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero fit)
    subst es
    rfl
  | succ B ih =>
    cases es with
    | nil => simp
    | cons e es =>
      rw [List.range_succ_eq_map,List.filterMap_cons,List.filterMap_map]
      simpa only [Function.comp_def,List.getElem?_cons_succ,List.getElem?_cons_zero]
        using congrArg (List.cons e) (ih es (Nat.le_of_succ_le_succ fit))

theorem readAll_exact (B : ℕ) (es : List Event) :
    H.readAll B (H.execute B es) =
      if B < (encode es).length then none else some es := by
  unfold readAll
  by_cases h : B < (encode es).length
  · simp [read_exact,h]
  · have fit := (count_le es).trans (Nat.le_of_not_gt h)
    simp only [read_exact,h,ite_false,Option.join]
    exact congrArg some (assemble es B fit)

theorem readAll_iff (B : ℕ) (es result : List Event) :
    H.readAll B (H.execute B es) = some result ↔ (encode es).length ≤ B ∧ result = es := by
  rw [readAll_exact,← recover_feed,recover_iff]

/-- The physical indexed readout gives a lossless `Log` interface on
any supported path. Reaching overflow is observable through `readAll`. -/
def log (B : ℕ) : Log where
  width := 2^(B+2)
  initial := start B
  update := H.step B
  decode q := (H.readAll B q).getD []

theorem log_exact (B : ℕ) (es : List Event) (fit : (encode es).length ≤ B) :
    (H.log B).decode (feed (H.log B).update (H.log B).initial es) = es := by
  change (H.readAll B (H.execute B es)).getD [] = _
  rw [(H.readAll_iff B es es).mpr ⟨fit,rfl⟩]
  rfl

end Processor
end OwfCommit.TranscriptBuffer
