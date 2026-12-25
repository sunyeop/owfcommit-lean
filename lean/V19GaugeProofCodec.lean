import V19GaugeProofWords
import V19RecordProofCodec
import V19ResponderProofLabel

/-! Total classical decoding after a coarse basis measurement, including
unreachable wire settings. -/
namespace OwfCommit.V19GaugeProof.Emit

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofJoin V19RoutineProofMul
open V19RoutineProofFlush V19RoutineProofRelease V19RoutineProofChoose
open V19RoutineProofPredicate (branch)
open V19RoutineProofSum (numEq)
open V19FlowProofPlan (Plan)
open V19ResponderProofData (Serves Access Slots)
open V19ResponderProofLocal (bind constant)
open V19ResponderProofCompose (thenDo transform fixed)
open V19ResponderProofLoop (loop atTick Iterate)
open V19DecodeProofLoad (gatesOf)
open V19DecodeProofList (Commands)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false


open ClassicalInteraction V19FiniteGateSet V19FiniteFlagPhase V19SZKPhaseToggle
open V19RoutineProofSub V19RoutineProofLoop V19RoutineProofBit
open V19RoutineProofList (concatenate)
open V19RoutineProofTable (Given)
open V19RoutineProofSequence (serial)
open V19CircuitProofTable (room lift index)
open V19GateStream (rawStep encodeStep)
open V19DecodeProofLoad (instructions cast_raw)
open V19SelectProofCommands (x cnot one)
open V19OpeningNativeControl (enableWire scratchWire dataWire)

variable {X : Type} {r n q m : X → ℕ} {u : X → Word}
    {s : ∀ i, Fin (n i) ↪ Fin (q i)}


open V19RecordProofCodec (cell injective_cell)

def cellCode (n : ℕ) : Option (Bits n) ↪ Bits (n+1) := ⟨cell,injective_cell⟩

def cellDecode {n : ℕ} (t : Bits (n+1)) : Option (Bits n) :=
  if t 0 then some (fun i => t i.succ) else none

theorem cell_inverse {n : ℕ} (z : Option (Bits n)) : cellDecode (cellCode n z) = z := by
  cases z <;> simp [cellDecode,cellCode,cell]

private theorem cell_round {n : ℕ} (t : Bits (n+1)) :
    (if t 0 then List.ofFn t else List.replicate (n+1) false) =
      List.ofFn (cellCode n (cellDecode t)) := by
  unfold cellDecode
  split
  · rename_i h
    apply congrArg List.ofFn
    funext i
    cases i using Fin.cases <;> simp [cellCode,cell,h]
  · exact (List.ofFn_const _ false).symm

theorem cell_decoder (N : Computes r u (digits n)) :
    Decoder r u (fun i => @cellDecode (n i)) (fun i z => List.ofFn (cellCode (n i) z)) := by
  intro Y t v a w H B
  have first := readBit (i := fun _ => 0) H.fit B (number H.fit 0)
  have count := plus H.fit (H.get N) (number H.fit 1)
  exact (byBit H.fit first B (uniformBits H.fit count false)).output fun _ => cell_round _

open V19ResponderProofLabel (code encode decode width)

private theorem record_round {n b : ℕ} (t : Bits (width n b)) :
    (if t 0 then List.ofFn t else List.replicate (width n b) false) =
      List.ofFn (code n b (decode n b t)) := by
  unfold V19ResponderProofLabel.decode
  split
  · rename_i h
    simp only [V19ResponderProofLabel.code, Function.Embedding.coeFn_mk, V19ResponderProofLabel.encode, Equiv.symm_apply_apply,
      V19FairTapeMachine.append_eq, Prod.mk.eta]
    apply congrArg List.ofFn
    rw [← h, Fin.cons_self_tail]
  · exact (List.ofFn_const _ false).symm

theorem record_decoder {b : X → ℕ}
    (N : Computes r u (digits fun i => width (n i) (b i))) :
    Decoder r u (fun i => decode (n i) (b i))
      (fun i z => List.ofFn (code (n i) (b i) z)) := by
  intro Y t v a w H B
  have first := readBit (i := fun _ => 0) H.fit B (number H.fit 0)
  exact (byBit H.fit first B (uniformBits H.fit (H.get N) false)).output fun _ => record_round _

end
end OwfCommit.V19GaugeProof.Emit
