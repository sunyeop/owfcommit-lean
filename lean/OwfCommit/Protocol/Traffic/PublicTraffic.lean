import OwfCommit.Protocol.Traffic.CompactOpening

/-! An online transcript records the messages actually exchanged. Fixed
public fields are implicit. A deviation carries the original word, even
if it is the one that makes the public check abort. The local slot number
also distinguishes prefixes separated only by silent operations. -/
namespace OwfCommit.PublicTraffic

structure Slot where
  sender : Option Message
  receiver : Option Message
  deriving DecidableEq

def Slot.both : Slot := ⟨none,none⟩
def Slot.fromReceiver : Slot := ⟨some [],none⟩
def Slot.fromSender : Slot := ⟨none,some []⟩
def Slot.ack : Slot := ⟨none,some [true]⟩
def Slot.silent : Slot := ⟨some [],some []⟩

def field (known : Option Message) (actual : Message) : Option Message :=
  if known = some actual then none else some actual

structure Event where
  tick : ℕ
  sender : Option Message
  receiver : Option Message
  deriving DecidableEq

def observe (j : ℕ) (s : Slot) (p : Message × Message) : List Event :=
  let x := field s.sender p.1
  let y := field s.receiver p.2
  if x.isNone && y.isNone then [] else [⟨j,x,y⟩]

@[simp] theorem observe_IH_prompt (j : ℕ) (row : Message) :
    observe j .fromReceiver ([],row) = [⟨j,none,some row⟩] := by simp [observe,Slot.fromReceiver,field]
@[simp] theorem observe_IH_reply (j : ℕ) (word : Message) :
    observe j .fromSender (word,[]) = [⟨j,some word,none⟩] := by simp [observe,Slot.fromSender,field]
@[simp] theorem observe_ack (j : ℕ) (word : Message) :
    observe j .ack (word,[true]) = [⟨j,some word,none⟩] := by simp [observe,Slot.ack,field]
@[simp] theorem observe_silent (j : ℕ) : observe j .silent ([],[]) = [] := rfl

/-- Only the program counter and successive observed events are stored. -/
abbrev History := ℕ × List Event
abbrev Schedule := Transcript → Slot

def encodeFrom (S : Schedule) (t : Transcript) : Transcript → List Event
  | [] => []
  | p :: rest => observe t.length (S t) p ++ encodeFrom S (t ++ [p]) rest

def pulse (j : ℕ) (events : List Event) : (Option Message × Option Message) × List Event :=
  match events with
  | [] => ((none,none),[])
  | e :: es => if e.tick = j then ((e.sender,e.receiver),es) else ((none,none),events)

def decodeFrom (S : Schedule) : ℕ → Transcript → List Event → Transcript
  | 0, _, _ => []
  | k+1, t, es =>
    let (pair,tail) := pulse t.length es
    let s := S t
    let p := (pair.1.getD (s.sender.getD []),pair.2.getD (s.receiver.getD []))
    p :: decodeFrom S k (t ++ [p]) tail

private theorem later (S : Schedule) (t rest : Transcript) (e : Event)
    (h : e ∈ encodeFrom S t rest) : t.length ≤ e.tick := by
  induction rest generalizing t with
  | nil => simp [encodeFrom] at h
  | cons p rest ih =>
    rcases List.mem_append.mp h with first | next
    · unfold observe at first
      dsimp only at first
      split at first <;> simp_all
    · exact (by simp : t.length ≤ (t++[p]).length).trans (ih _ next)

private theorem pulse_later (j : ℕ) (es : List Event) (h : ∀ e ∈ es, j < e.tick) :
    pulse j es = ((none,none),es) := by
  cases es with
  | nil => rfl
  | cons e es => simp [pulse,(h e List.mem_cons_self).ne']

private theorem pulse_observe (j : ℕ) (s : Slot) (p : Message × Message)
    (es : List Event) (next : ∀ e ∈ es, j < e.tick) :
    pulse j (observe j s p ++ es) = ((field s.sender p.1,field s.receiver p.2),es) := by
  cases x : field s.sender p.1 <;> cases y : field s.receiver p.2 <;>
    simp [observe,x,y,pulse]
  exact pulse_later j es next

private theorem recover_field (k : Option Message) (m : Message) :
    (field k m).getD (k.getD []) = m := by
  by_cases h : k = some m
  · simp [field,h]
  · simp [field,h]

theorem decode_encode (S : Schedule) (t rest : Transcript) :
    decodeFrom S rest.length t (encodeFrom S t rest) = rest := by
  induction rest generalizing t with
  | nil => rfl
  | cons p rest ih =>
    have next (e : Event) (h : e ∈ encodeFrom S (t ++ [p]) rest) : t.length < e.tick := by
      have := later S (t ++ [p]) rest e h
      simpa using this
    simp only [List.length_cons,encodeFrom,decodeFrom,pulse_observe _ _ _ _ next,
      recover_field,Prod.mk.eta,ih]

def pack (S : Schedule) (t : Transcript) : History := (t.length,encodeFrom S [] t)
def unpack (S : Schedule) (h : History) := decodeFrom S h.1 [] h.2

def codec (S : Schedule) : CompactOpening.Codec History where
  pack := pack S
  unpack := unpack S
  unpack_pack t := decode_encode S [] t

theorem encode_append (S : Schedule) (t u v : Transcript) :
    encodeFrom S t (u++v) = encodeFrom S t u ++ encodeFrom S (t++u) v := by
  induction u generalizing t with
  | nil => simp [encodeFrom]
  | cons p u ih => simp [encodeFrom,ih,List.append_assoc]

theorem online (S : Schedule) (t : Transcript) (p : Message × Message) :
    pack S (t++[p]) = (t.length+1,(pack S t).2 ++ observe t.length (S t) p) := by
  simp [pack,encode_append,encodeFrom]

theorem event_count (S : Schedule) (t u : Transcript) : (encodeFrom S t u).length ≤ u.length := by
  induction u generalizing t with
  | nil => rfl
  | cons p u ih =>
    simp only [encodeFrom,List.length_append,List.length_cons]
    have h : (observe t.length (S t) p).length ≤ 1 := by unfold observe; dsimp only; split <;> simp
    have := ih (t++[p])
    omega

end OwfCommit.PublicTraffic
