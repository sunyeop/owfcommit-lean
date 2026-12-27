import OwfCommit.Circuits.Control.FeedforwardCode
import OwfCommit.Simulation.VerifierInput.Field
import OwfCommit.Circuits.Uniform.CanonicalFamily

/-! # Reading canonical descriptions back from the emitted bytes -/
namespace OwfCommit.CircuitFrames

open WordAlgorithmPair (pack)
open WordAlgorithmSlice (joinWords)
open WordAlgorithmFields (guess fields nth)
open WordAlgorithmSequence (serial chunk)
open VerifierInputField (peek peek_ok)
open FiniteGateSet (RawStep decodeStep)
open VerifierInputWalk (Steps)
open GateStream (encodeStep rawStep)
open FrontierCircuit (emitted)

set_option maxHeartbeats 780000
set_option backward.isDefEq.respectTransparency false

def unpack (w : Message) := (GraphWire.readUnary w).getD (0,[])

@[simp] theorem unpack_pack (n : ℕ) (w : Message) : unpack (pack n w) = (n,w) := by
  change (GraphWire.readUnary (List.replicate n true ++ false :: w)).getD _ = _
  rw [GraphWire.readUnary_prefix]
  rfl

def split (w : Message) : Message × Message :=
  let x := unpack w
  (x.2.take x.1,x.2.drop x.1)

@[simp] theorem split_join (v w : Message) : split (joinWords v w) = (v,w) := by
  simp [split,joinWords]

def entries (n : ℕ) (w : Message) := List.ofFn (guess n w)

theorem entries_fields {n : ℕ} (v : Fin n → Message) :
    entries n (fields v) = List.ofFn v := by
  have h : guess n (fields v) = v := by
    funext i
    have z := nth v [] i
    rw [List.append_nil] at z
    exact z
  exact congrArg List.ofFn h

theorem entries_chunk {α : Type} (e : α → Message) (v : List α) :
    entries v.length (chunk e v) = v.map e := by
  have h : fields (fun i => e (v.get i)) = chunk e v := by
    rw [WordAlgorithmFields.fields_eq,WordAlgorithmSequence.flat]
  rw [← h,entries_fields]
  change List.ofFn (e ∘ v.get) = _
  rw [← List.map_ofFn,List.ofFn_get]

def steps (w : Message) : List RawStep :=
  let v := unpack w
  (entries v.1 v.2).map peek

@[simp] theorem steps_serial (l : List RawStep) : steps (serial encodeStep l) = l := by
  have h : peek ∘ encodeStep = id := funext fun i => by
    have ok := peek_ok i []
    rw [List.append_nil] at ok
    exact ok
  simp only [steps,serial,unpack_pack,entries_chunk,List.map_map,h,List.map_id]

def read (q : ℕ) (w : Message) : Steps q := (steps w).filterMap (decodeStep q)

@[simp] theorem read_serial {q : ℕ} (w : Steps q) :
    read q (serial encodeStep (w.map rawStep)) = w := by
  rw [read,steps_serial,emitted]

theorem serial_injective : Function.Injective (serial encodeStep) :=
  Function.LeftInverse.injective steps_serial

end OwfCommit.CircuitFrames
