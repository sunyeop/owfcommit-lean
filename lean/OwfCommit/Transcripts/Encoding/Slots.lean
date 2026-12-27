import OwfCommit.Transcripts.Encoding.Register

/-!
# A fixed-width port for every wire event

Each of the four input fields has B+1 data positions and a delimiter.
Even an arbitrarily long field can therefore be processed using its
bounded prefix. The extra data position guarantees that shortening an
oversized argument can never turn overflow into a successful write.
-/
namespace OwfCommit.TranscriptBuffer
open TranscriptBridge
open CircuitBoolean.Clock (pad pad_length decode_pad)
set_option maxHeartbeats 350000

def clip (B : ℕ) (f : Fields) : Fields :=
  ⟨f.tag.take (B+1),f.edge.take (B+1),f.input.take (B+1),f.reply.take (B+1)⟩

def slots (B : ℕ) (f : Fields) : Message :=
  pad (B+1) f.tag ++ pad (B+1) f.edge ++ pad (B+1) f.input ++ pad (B+1) f.reply

@[simp] theorem slots_length (B : ℕ) (f : Fields) :
    (slots B f).length = 4 * (B+2) := by
  simp only [slots,List.length_append,pad_length]
  omega

def slot (B : ℕ) (w : Message) : Message := CircuitNP.decode (w.take (B+2))

def unslot (B : ℕ) (w : Message) : Fields :=
  let v := w.drop (B+2)
  let u := v.drop (B+2)
  ⟨slot B w,slot B v,slot B u,slot B (u.drop (B+2))⟩

private theorem take_port (B : ℕ) (x t : Message) :
    (pad (B+1) x ++ t).take (B+2) = pad (B+1) x := by
  simpa only [pad_length] using (List.take_left (l₁ := pad (B+1) x) (l₂ := t))

private theorem drop_port (B : ℕ) (x t : Message) :
    (pad (B+1) x ++ t).drop (B+2) = t := by
  simpa only [pad_length] using (List.drop_left (l₁ := pad (B+1) x) (l₂ := t))

@[simp] theorem unslot_slots (B : ℕ) (f : Fields) : unslot B (slots B f) = clip B f := by
  have last := take_port B f.reply []
  rw [List.append_nil] at last
  simp only [slots,unslot,slot,List.append_assoc,drop_port,take_port,last,decode_pad,clip]

theorem clip_identity {B : ℕ} {f : Fields} (h : f.encode.length ≤ B) : clip B f = f := by
  rw [Fields.length] at h
  simp only [clip,List.take_of_length_le (show f.tag.length ≤ B+1 by omega),
    List.take_of_length_le (show f.edge.length ≤ B+1 by omega),
    List.take_of_length_le (show f.input.length ≤ B+1 by omega),
    List.take_of_length_le (show f.reply.length ≤ B+1 by omega)]

theorem clip_fit {B : ℕ} {f : Fields} (h : (clip B f).encode.length ≤ B) : clip B f = f := by
  simp only [Fields.length,clip,List.length_take] at h
  apply clip_identity
  rw [Fields.length]
  omega

/-- A bounded port gives the exact same next register on every state,
including an already overflowing one. -/
theorem append_clip (B : ℕ) (s : Message) (f : Fields) :
    append B s (clip B f).encode = append B s f.encode := by
  by_cases e : clip B f = f
  · rw [e]
  · have a : B < f.encode.length := Nat.lt_of_not_ge (fun h => e (clip_identity h))
    have b : B < (clip B f).encode.length := Nat.lt_of_not_ge (fun h => e (clip_fit h))
    have p : B < (CircuitNP.decode s.tail ++ f.encode).length := by rw [List.length_append]; omega
    have q : B < (CircuitNP.decode s.tail ++ (clip B f).encode).length := by rw [List.length_append]; omega
    simp only [append,stash,p,q,ite_true]

/-- Input preparation may generate only the first B+1 unary bits of
an edge number before handing it to the bounded port. -/
theorem slots_prefix (B : ℕ) (f : Fields) : slots B (clip B f) = slots B f := by
  simp only [slots,clip,CircuitBoolean.Clock.pad_eq,List.take_take,min_self]

theorem slots_exchange (B i : ℕ) (x : Message) (y : Option Message) :
    slots B (fields (.exchange i x y)) =
      slots B (fields (.exchange (min (B+1) i) (x.take (B+1)) (y.map (·.take (B+1))))) := by
  have h : List.replicate (min (B+1) i) true = (List.replicate i true).take (B+1) := by simp
  cases y <;> simp only [fields,Option.map,slots,h,CircuitBoolean.Clock.pad_eq,
    List.take_take,min_self]

theorem slots_deliver (B : ℕ) (x : Message) :
    slots B (fields (.deliver x)) = slots B (fields (.deliver (x.take (B+1)))) := by
  simp only [fields,slots,CircuitBoolean.Clock.pad_eq,List.take_take,min_self]

end OwfCommit.TranscriptBuffer
