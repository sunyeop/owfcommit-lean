import V19SendProofCode
import V19ClosingProofObserver
import V19ScheduleProofPlan
import V19BootProofTape

/-! The sender observer reads the compact binary encoding of the basis
index. The fixed-width measurement is truncated or padded before the
index is serialized. Timeout and unsuccessful decoding remain distinct
from a successful report with empty message and control fields. -/
namespace OwfCommit.V19SendProofObserver

open ClassicalInteraction
open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofJoin V19RoutineProofSlice
open V19RoutineProofRelease (literal)
open V19RoutineProofTrace (record)
open V19CircuitProofPacket (cat)
open V19RoutineProofPredicate (natLt)
open V19DecodeProofReport (save observed decode)
open V19UniformSender (Program Query operation observer interpreter)
open V19SharedOpening (decodeReport observe)
open V19ScheduleProofPlan (pad)
open V19FiniteGateSet (basis)
open V19SendProofCode (Generated)
open V19NPRowCodec (encodeNat)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

def encode : Option (Word × Word) → Word
  | none => [false]
  | some (m,c) => true :: (GraphWire.frame m ++ c)

theorem restore (b : Option (Word × Word)) : (decide (0 < (save b).length)) :: save b = encode b := by
  rcases b with _ | ⟨m,c⟩
  · rfl
  · simp [save,encode,GraphWire.frame]

variable {X : Type} {r n j k e : X → ℕ} {u c : X → Word} {t : X → Transcript}
    {q : X → Query}

theorem serialize {f : X → Option (Word × Word)} (input : Fits r u)
    (H : Computes r u (fun i => save (f i))) :
    Computes r u (fun i => encode (f i)) :=
  (cat input (natLt input (number input 0) (V19HonestProofBits.len input H)) H).output
    (fun i => restore (f i))

theorem resize (Y : ∀ i, Bits (k i)) (input : Fits r u)
    (E : Computes r u (digits e)) (Yc : Computes r u (fun i => List.ofFn (Y i))) :
    Computes r u (fun i => List.ofFn (pad (e i) (Y i))) :=
  (take input (cat input Yc (V19RoutineProofBit.uniformBits input E false)) E).output
    (fun _ => V19BootProofTape.padded _ _)

theorem result (A : Program) (Y : ∀ i, Bits (k i)) (input : Fits r u)
    (N : Computes r u (digits n)) (D : Generated A r u n q)
    (Yc : Computes r u (fun i => List.ofFn (Y i))) :
    Computes r u (fun i =>
      let v := operation A (n i) (q i)
      (observe (observer A) (n i) (v.2 ++
        encodeNat (basis v.1.env (pad v.1.env (Y i))).val)).val) := by
  let b := fun i => pad (operation A (n i) (q i)).1.env (Y i)
  have Z : Computes r u (fun i => List.ofFn ((basis _).symm (basis _ (b i)))) :=
    (resize Y input D.1 Yc).output (fun i => by rw [Equiv.symm_apply_apply])
  have code := V19ClosingProof.encode_index (q := fun i => (operation A (n i) (q i)).1.env)
    input (j := fun i => basis _ (b i)) Z
  exact observed input (observer A) (cat input D.2.2 code) N

theorem report (P : BitProtocol) (A : Program) (Y : ∀ i, Bits (k i))
    (input : Fits r u) (N : Computes r u (digits n)) (J : Computes r u (digits j))
    (T : Computes r u (fun i => record (t i))) (C : Computes r u c)
    (Yc : Computes r u (fun i => List.ofFn (Y i))) :
    Computes r u (fun i =>
      let v := operation A (n i) (.send (n i) (j i) (t i) (c i))
      encode (((interpreter.circuit P A (n i)).send (j i) (t i) (c i)).report
        (basis v.1.env (pad v.1.env (Y i))))) :=
  serialize input (decode input (result A Y input N (V19SendProofCode.send A input N J T C) Yc))

theorem read (A : Program) (Y : ∀ i, Bits (k i))
    (input : Fits r u) (N : Computes r u (digits n))
    (T : Computes r u (fun i => record (t i))) (C : Computes r u c)
    (Yc : Computes r u (fun i => List.ofFn (Y i))) :
    Computes r u (fun i =>
      let v := operation A (n i) (.read (n i) (t i) (c i))
      [(observe (observer A) (n i) (v.2 ++
        encodeNat (basis v.1.env (pad v.1.env (Y i))).val)).val.headD false]) :=
  V19HonestProofPeek.at_head input (result A Y input N (V19SendProofCode.read A input N T C) Yc)

end
end OwfCommit.V19SendProofObserver
