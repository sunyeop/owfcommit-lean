import OwfCommit.Circuits.Uniform.CanonicalBytesPacket
import OwfCommit.Circuits.Control.FeedforwardPrefix

/-!
# One complete circuit per canonical tape

The declared count and the frames determine all gate fields even if
another message follows. Canonical codes are prefix-free. When a caller
wants one packet out of a longer stream, the prefix reader returns the
exact unconsumed suffix.
-/
namespace OwfCommit.CanonicalCircuit

open CircuitFrames (unpack_append entries entries_suffix)
open FrontierCircuit (Legal)
open WordAlgorithmFields (fields fields_eq)
open WordAlgorithmSequence (serial chunk flat)
open FiniteGateSet (RawStep)
open GateStream (encodeStep)
open VerifierInputField (peek peek_ok)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

private theorem frame_tail (l : List RawStep) (t : Message) :
    entries l.length (chunk encodeStep l ++ t) = l.map encodeStep := by
  have f : fields (fun i => encodeStep (l.get i)) = chunk encodeStep l := by
    rw [fields_eq,flat]
  rw [← f,entries_suffix]
  change List.ofFn (encodeStep ∘ l.get) = _
  rw [← List.map_ofFn,List.ofFn_get]

private theorem steps_tail (l : List RawStep) (t : Message) :
    CircuitFrames.steps (serial encodeStep l ++ t) = l := by
  have h : peek ∘ encodeStep = id := funext fun s => by
    simpa using peek_ok s []
  simp only [CircuitFrames.steps,serial,unpack_append,frame_tail,List.map_map,h,List.map_id]

theorem raw_suffix (q : ℕ) (l : List RawStep) (t : Message) :
    raw (describe q l ++ t) = (q,l) := by
  simp only [raw,describe,unpack_append,steps_tail]

theorem Packet.separate {P Q : Packet} {s t : Message} :
    P.code ++ s = Q.code ++ t ↔ P = Q ∧ s = t := by
  constructor
  · intro e
    have h := congrArg raw e
    simp only [Packet.code,raw_suffix] at h
    have same : P = Q := Packet.code_injective
      (congrArg (fun x : ℕ × List RawStep => describe x.1 x.2) h)
    subst Q
    exact ⟨rfl,List.append_cancel_left e⟩
  · rintro ⟨rfl,rfl⟩
    rfl

/-- Even an illegal raw command cannot be hidden by adding a suffix. -/
theorem decode_append_iff (q : ℕ) (l : List RawStep) (t : Message) :
    (decode (describe q l ++ t)).isSome ↔ Legal q l ∧ t = [] := by
  constructor
  · intro e
    obtain ⟨P,h⟩ := Option.isSome_iff_exists.mp e
    have eq := decode_iff.mp h
    have both := congrArg raw eq
    rw [raw_suffix,Packet.code,raw_describe] at both
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj both
    have same := (Packet.separate (P := P) (Q := P) (s := t) (t := [])).mp
      (by rw [List.append_nil]; exact eq)
    exact ⟨P.legal,same.2⟩
  · rintro ⟨h,rfl⟩
    rw [List.append_nil,decode_describe_iff]
    exact h

theorem decode_trailing (P : Packet) (b : Bool) (t : Message) :
    decode (P.code ++ b :: t) = none := by
  cases e : decode (P.code ++ b :: t) with
  | none => rfl
  | some Q =>
    have h := decode_iff.mp e
    have no := (Packet.separate (P := P) (Q := Q) (s := b :: t) (t := [])).mp
      (by rw [List.append_nil]; exact h)
    cases no.2

theorem readCircuit_trailing (P : Packet) (b : Bool) (t : Message) :
    readCircuit (P.code ++ b :: t) = none := by
  rw [readCircuit_eq,decode_trailing]
  rfl

def readPrefix (w : Message) : Option (Packet × Message) :=
  let P := fromCommands (raw w).1 (raw w).2
  let t := w.drop P.code.length
  if P.code ++ t = w then some (P,t) else none

theorem readPrefix_code (P : Packet) (t : Message) :
    readPrefix (P.code ++ t) = some (P,t) := by
  have h : fromCommands (raw (P.code ++ t)).1 (raw (P.code ++ t)).2 = P := by
    rw [Packet.code,raw_suffix]
    simp only [fromCommands,Packet.commands,FrontierCircuit.emitted]
  simp only [readPrefix,h,List.drop_left,ite_true]

theorem readPrefix_iff {w t : Message} {P : Packet} :
    readPrefix w = some (P,t) ↔ w = P.code ++ t := by
  constructor
  · unfold readPrefix
    dsimp only
    split
    · intro e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
      exact Eq.symm (by assumption)
    · simp
  · rintro rfl
    exact readPrefix_code P t

end OwfCommit.CanonicalCircuit
