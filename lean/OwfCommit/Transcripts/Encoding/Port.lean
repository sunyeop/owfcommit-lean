import OwfCommit.Transcripts.Encoding.Slots

/-!
# One word operation for both recording and indexed readout

The command bit, the register contents and all event fields are ordinary
input wires. All requests at a given capacity have the same length.
Readout distinguishes overflow, end of data, and an actual event.
-/
namespace OwfCommit.TranscriptBuffer
open TranscriptBridge
open CircuitBoolean.Clock (decode_pad)
open WordAlgorithmFrame (leading leading_pack)
open WordAlgorithmPair (pack)
set_option maxHeartbeats 450000

def answer (B : ℕ) : Option Event → Message
  | none => [false,false]
  | some e => false :: true :: slots B (fields e)

def inspect (B : ℕ) (s : Message) (i : ℕ) : Message :=
  let w := suffix i (CircuitNP.decode s.tail)
  if s.take 1 = [true] then [true]
  else if w = [] then [false,false] else false :: true :: slots B (first w)

/-- `none` is overflow and `some none` is the end of the transcript.
The remaining case returns the actual event. -/
def readAnswer (B : ℕ) : Message → Option (Option Event)
  | false::true::w => some (some (unslot B w).event)
  | [false,false] => some none
  | _ => none

theorem inspect_stash (B : ℕ) (es : List Event) (i : ℕ) :
    inspect B (stash B (encode es)) i =
      if B < (encode es).length then [true] else answer B es[i]? := by
  by_cases h : B < (encode es).length
  · rw [stash,ite_eq_left h,ite_eq_left h]
    rfl
  · rw [stash,ite_eq_right h,ite_eq_right h,← List.head?_drop]
    simp only [inspect,ok,List.tail_cons,decode_pad,List.take_of_length_le (Nat.le_of_not_gt h),
      suffix_encode]
    cases es.drop i with
    | nil => rfl
    | cons e t =>
      have ne : encode (e::t) ≠ [] := by
        intro eq
        have bound := count_le (e::t)
        simp [eq] at bound
      rw [ite_eq_right (by simp),ite_eq_right ne,encode_cons,packet,first_encode]
      rfl

theorem read_answer {B : ℕ} {es : List Event} (fit : (encode es).length ≤ B) (i : ℕ) :
    readAnswer B (answer B es[i]?) = some es[i]? := by
  cases h : es[i]? with
  | none => rfl
  | some e =>
    have drop : (es.drop i).head? = some e := (List.head?_drop ..).trans h
    obtain ⟨t,ht⟩ := List.head?_eq_some_iff.mp drop
    have le := WordAlgorithmScan.suffix (encode es) (4*i)
    change (suffix i (encode es)).length ≤ _ at le
    rw [suffix_encode,ht,encode_cons,List.length_append,packet] at le
    have enough : (fields e).encode.length ≤ B := by omega
    simp [readAnswer,answer,clip_identity enough]

def request (B : ℕ) (read : Bool) (q : Register B) (f : Fields) : Message :=
  pack B (read :: (bits q ++ slots B f))

def write (B : ℕ) (q : Register B) (e : Event) := request B false q (fields e)

def query (B : ℕ) (q : Register B) (i : ℕ) :=
  request B true q ⟨[],List.replicate (min i (B+1)) true,[],[]⟩

def arity (B : ℕ) := 6*B + 12

@[simp] theorem request_length (B : ℕ) (read : Bool) (q : Register B) (f : Fields) :
    (request B read q f).length = arity B := by
  simp only [request,WordAlgorithmPair.pack_len,List.length_cons,List.length_append,
    bits_length,slots_length,arity]
  omega

def body (w : Message) : Message := w.drop (leading w+1)

/-- This single total operation works for every register width. -/
def operate (w : Message) : Message :=
  let B := leading w
  let z := body w
  let s := z.tail.take (B+2)
  let f := unslot B (z.tail.drop (B+2))
  if z.take 1 = [true] then inspect B s f.edge.length else append B s f.encode

private theorem body_pack (B : ℕ) (w : Message) : body (pack B w) = w := by
  have h : (List.replicate B true ++ [false]).length = B+1 := by simp
  rw [body,leading_pack,← h]
  exact (show pack B w = (List.replicate B true ++ [false]) ++ w by
    simp [pack,StackProgramUnary.ones]) ▸ List.drop_left

theorem operate_request (B : ℕ) (read : Bool) (q : Register B) (f : Fields) :
    operate (request B read q f) =
      if read then inspect B (bits q) (min (B+1) f.edge.length)
      else append B (bits q) f.encode := by
  have t := List.take_left (l₁ := bits q) (l₂ := slots B f)
  have d := List.drop_left (l₁ := bits q) (l₂ := slots B f)
  rw [bits_length] at t d
  simp only [operate,request,body_pack,leading_pack,List.tail_cons,t,d,unslot_slots,append_clip]
  cases read <;> simp [clip]

/-- Every step agrees with the online update, even on overflow and
irrespective of the input lengths of the event's fields. -/
theorem operate_write (B : ℕ) (q : Register B) (e : Event) :
    operate (write B q e) = bits (update B e q) := by
  rw [write,operate_request,update,bits_load]
  rfl

theorem operate_query (B : ℕ) (es : List Event) (i : ℕ) :
    operate (query B (feed (update B) (start B) es) i) =
      if B < (encode es).length then [true] else answer B es[i]? := by
  rw [query,operate_request,ite_eq_left rfl,stored,inspect_stash,List.length_replicate]
  split
  · rfl
  · rename_i h
    by_cases small : i ≤ B+1
    · rw [min_eq_left small,min_eq_right small]
    · have le := count_le es
      rw [min_eq_right (Nat.le_of_not_ge small),min_self,List.getElem?_eq_none (by omega),
        List.getElem?_eq_none (by omega)]

theorem query_result (B : ℕ) (es : List Event) (i : ℕ) :
    readAnswer B (operate (query B (feed (update B) (start B) es) i)) =
      if B < (encode es).length then none else some es[i]? := by
  rw [operate_query]
  split
  · rfl
  · rename_i h
    exact read_answer (Nat.le_of_not_gt h) i

end OwfCommit.TranscriptBuffer
