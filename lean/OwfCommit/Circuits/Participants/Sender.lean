import OwfCommit.Circuits.Control.Control

/-! # The interactive bit sender, opening and final test -/
namespace OwfCommit.CircuitModel
open ClassicalInteraction NativeSenderOpening ProverInstruments
open SharedOpening
open SharedOpeningProgram (Hardware guarded)
open SenderMachine (Query)
open NPRowCodec (encodeNat)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

namespace Interface
variable (A : Interface)

def memory (n : ℕ) := 2^(A.source n).bits

/-- Unlike the graph prover, the bit sender receives a length-delimited
integer encoding of the measured index. -/
def sendOn (n : ℕ) (w : Message) {d : ℕ} (op : Port d × Bool) : Action Message d :=
  op.1.measure fun i => decodeReport (A.result n op.2 (w ++ encodeNat i.val))

def readOn (n : ℕ) (w : Message) {d : ℕ} (op : Port d × Bool) : Instrument Bool d :=
  op.1.test fun i => (A.result n op.2 (w ++ encodeNat i.val)).headD false

/-- The same unmeasured computational basis label determines both B and W.
Only the challenger decides whether to dephase B. -/
def label (n : ℕ) (t : Transcript) (c : Message) (i : ℕ) : Bool × Message :=
  let z := A.read n ((Query.label n t c).encode ++ encodeNat i)
  (z.headD false,z.drop 1)

def sender (n : ℕ) : Circuit where
  memory := A.memory n
  output := A.memory n
  Control := Message
  control := []
  initial := (A.source n).port.initial
  send j t c :=
    let w := (Query.send n j t c).encode
    A.sendOn n w (A.select n (A.memory n) w)
  prepare t c := (A.select n (A.memory n) (Query.prepare n t c).encode).1.discard
  bit t c i := (A.label n t c i.val).1
  witness t c i := (A.label n t c i.val).2
  distinguish t c :=
    let w := (Query.read n t c).encode
    A.readOn n w (A.select n (A.memory n) w)

end Interface

open SenderMachine (operation describe initialized initializeSource source memory observer)
open SharedOpeningProgram (adaptive)
open GateOpening (Initialized)
open private OwfCommit.SharedOpeningProgram.noGate from OwfCommit.Model.SharedOpeningProgram

/-- Read an actual output word. Both the valid and rejected guard cases are
included, for arbitrary classical payloads. -/
private theorem result_eq (M : Hardware) (n : ℕ) (q : Query) (i : ℕ) :
    (machine M).result n ((machine M).select n (memory M n) q.encode).2 (q.encode ++ encodeNat i) =
      (observe (observer M) n ((operation M n q).2 ++ encodeNat i)).val := by
  cases h : adaptive M n (memory M n) q.encode with
  | some W =>
    simp only [Interface.select,machine,operation,h,Option.map_some]
    rfl
  | none =>
    simp only [Interface.select,machine,operation,h,Option.map_none]
    exact (SharedOpeningProgram.guarded_false _ _ _).symm

private theorem port_eq (M : Hardware) (n : ℕ) (q : Query) :
    ((machine M).select n (memory M n) q.encode).1 = physical (operation M n q).1 := by
  cases h : adaptive M n (memory M n) q.encode <;>
    simp only [Interface.select,machine,operation,h,Option.map_none,Option.map_some]
  rfl

/-- Equality before averaging over the honest receiver's coins. In particular
it preserves both binary tests and the coherent opening interaction. -/
theorem machine_sender (M : Hardware) (P : BitProtocol) (n : ℕ) :
    (machine M).sender n = SenderMachine.interpreter.circuit P M n := by
  change _ = (describe P M n).actual
  rw [← SenderMachine.ideal_eq_actual]
  unfold Interface.sender
  congr 1
  · funext j t c
    unfold Interface.sendOn
    change (((machine M).select n (memory M n) (Query.send n j t c).encode).1.measure
      fun i => decodeReport ((machine M).result n
        ((machine M).select n (memory M n) (Query.send n j t c).encode).2
        ((Query.send n j t c).encode ++ encodeNat i.val))) = _
    simp only [result_eq]
    rw [port_eq]
    rfl
  · funext t c
    change ((machine M).select n (memory M n) (Query.prepare n t c).encode).1.discard = _
    rw [port_eq]
    rfl
  · funext t c
    unfold Interface.readOn
    change (((machine M).select n (memory M n) (Query.read n t c).encode).1.test
      fun i => ((machine M).result n
        ((machine M).select n (memory M n) (Query.read n t c).encode).2
        ((Query.read n t c).encode ++ encodeNat i.val)).headD false) = _
    simp only [result_eq]
    rw [port_eq]
    rfl

end
end OwfCommit.CircuitModel
