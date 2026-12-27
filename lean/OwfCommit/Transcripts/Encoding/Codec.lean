import OwfCommit.Transcripts.Simulation.Wire
import OwfCommit.Machines.WordAlgorithms.Scan

/-!
# A self-delimiting binary encoding of wire events

Use four length-delimited fields per event. The tag distinguishes absence
of a reply from a reply carrying the empty string. The edge index uses
unary notation. The decoder has a finite input-length loop and checks its
result by re-encoding, so it also rejects malformed inputs.
-/
namespace OwfCommit.TranscriptBuffer
open TranscriptBridge GraphWire
open WordAlgorithmFrame (value)
open WordAlgorithmScan (skip past)
set_option maxHeartbeats 500000

structure Fields where
  tag : Message
  edge : Message
  input : Message
  reply : Message
  deriving DecidableEq

def fields : Event → Fields
  | .exchange i x none => ⟨[false,false,false],List.replicate i true,x,[]⟩
  | .exchange i x (some y) => ⟨[false,false,true],List.replicate i true,x,y⟩
  | .challenge none => ⟨[false,true,false],[],[],[]⟩
  | .challenge (some false) => ⟨[false,true,true],[],[],[]⟩
  | .challenge (some true) => ⟨[true,false,false],[],[],[]⟩
  | .deliver x => ⟨[true,false,true],[],x,[]⟩
  | .abort => ⟨[true,true,false],[],[],[]⟩

def Fields.event (f : Fields) : Event :=
  match f.tag with
  | [false,false,false] => .exchange f.edge.length f.input none
  | [false,false,true] => .exchange f.edge.length f.input (some f.reply)
  | [false,true,false] => .challenge none
  | [false,true,true] => .challenge (some false)
  | [true,false,false] => .challenge (some true)
  | [true,false,true] => .deliver f.input
  | _ => .abort

@[simp] theorem fields_event (e : Event) : (fields e).event = e := by
  cases e with
  | exchange i x y => cases y <;> simp [fields,Fields.event]
  | challenge c => rcases c with _ | (_ | _) <;> rfl
  | _ => rfl

def Fields.encode (f : Fields) : Message :=
  frame f.tag ++ frame f.edge ++ frame f.input ++ frame f.reply

theorem Fields.length (f : Fields) :
    f.encode.length = 4 + 2 * (f.tag.length + f.edge.length + f.input.length + f.reply.length) := by
  simp only [Fields.encode,List.length_append,frame_length]
  omega

def packet (e : Event) : Message := (fields e).encode

/-- Exact transmission parameters entering the cost of one event. -/
def payload : Event → ℕ
  | .exchange i x y => i + x.length + (y.getD []).length
  | .deliver x => x.length
  | _ => 0

theorem packet_length (e : Event) : (packet e).length = 10 + 2 * payload e := by
  rw [packet,Fields.length]
  cases e with
  | exchange i x y => cases y <;> simp [fields,payload] <;> omega
  | challenge c => rcases c with _ | (_ | _) <;> rfl
  | deliver x => simp [fields,payload]; omega
  | abort => rfl

def encode (events : List Event) : Message := events.flatMap packet

@[simp] theorem encode_nil : encode [] = [] := rfl

theorem encode_cons (e : Event) (es : List Event) :
    encode (e::es) = packet e ++ encode es := rfl

theorem encode_append (es fs : List Event) : encode (es ++ fs) = encode es ++ encode fs :=
  List.flatMap_append

theorem encoded_length (es : List Event) :
    (encode es).length = 10 * es.length + 2 * (es.map payload).sum := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [encode_cons,List.length_append,packet_length,ih,List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem count_le (es : List Event) : es.length ≤ (encode es).length := by
  rw [encoded_length]
  omega

def first (w : Message) : Fields :=
  ⟨value w,value (skip w 1),value (skip w 2),value (skip w 3)⟩

@[simp] theorem first_encode (f : Fields) (w : Message) : first (f.encode ++ w) = f := by
  simp only [first,Fields.encode,List.append_assoc,past,WordAlgorithmScan.skip_zero,
    WordAlgorithmScan.left]

@[simp] theorem skip_encode (f : Fields) (w : Message) : skip (f.encode ++ w) 4 = w := by
  simp only [Fields.encode,List.append_assoc,past,WordAlgorithmScan.skip_zero]

/-- A whole-event offset is four field offsets. Empty suffixes stay empty. -/
def suffix (i : ℕ) (w : Message) : Message := skip w (4*i)

theorem suffix_encode (i : ℕ) (es : List Event) :
    suffix i (encode es) = encode (es.drop i) := by
  induction i generalizing es with
  | zero => simp [suffix]
  | succ i ih =>
    cases es with
    | nil =>
      apply List.eq_nil_of_length_eq_zero
      exact Nat.eq_zero_of_le_zero (WordAlgorithmScan.suffix [] _)
    | cons e es =>
      rw [List.drop_succ_cons,← ih,suffix,suffix,encode_cons,packet,Nat.mul_succ,skip,
        Function.iterate_add_apply]
      exact congrArg (fun v => skip v (4*i)) (skip_encode (fields e) (encode es))

def unpack : ℕ → Message → List Event
  | 0, _ => []
  | _+1, [] => []
  | k+1, b::v => (first (b::v)).event :: unpack k (skip (b::v) 4)

theorem unpack_encode (es : List Event) (k : ℕ) (fit : es.length ≤ k) :
    unpack k (encode es) = es := by
  induction es generalizing k with
  | nil => cases k <;> rfl
  | cons e es ih =>
    cases k with
    | zero => simp at fit
    | succ k =>
      have ne : encode (e::es) ≠ [] := by
        intro eq
        have h := count_le (e::es)
        simp [eq] at h
      have step (w : Message) (h : w ≠ []) :
          unpack (k+1) w = (first w).event :: unpack k (skip w 4) := by
        cases w
        · exact False.elim (h rfl)
        · rfl
      rw [step _ ne,encode_cons,packet,first_encode,fields_event,skip_encode,
        ih k (Nat.le_of_succ_le_succ fit)]

def decode (w : Message) : Option (List Event) :=
  let es := unpack w.length w
  if encode es = w then some es else none

@[simp] theorem decode_encode (es : List Event) : decode (encode es) = some es := by
  simp [decode,unpack_encode es _ (count_le es)]

theorem decode_iff (w : Message) (es : List Event) : decode w = some es ↔ encode es = w := by
  constructor
  · intro h
    simp only [decode] at h
    split at h
    · rename_i eq
      exact (congrArg encode (Option.some.inj h)).symm.trans eq
    · contradiction
  · rintro rfl
    exact decode_encode _

theorem encode_injective : Function.Injective encode := by
  intro s t h
  simpa using congrArg decode h

end OwfCommit.TranscriptBuffer
