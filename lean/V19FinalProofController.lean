import V19FinalProofTable
import V19FinalProofUniform
import V19SourceDeviceProofOverwrite

/-! Uniform execution of all ordinary and checked slots with a single clock. -/
namespace OwfCommit.V19FinalProof

open ClassicalInteraction V19MotionProof V19GaugeProof
open V19GaugeProof.Bank (Factors up label active slotRepair)
open V19SlotProofValid (start live size)
open V19SlotProofNested (Tag both)
open V19SlotProofLayout (Recorded wires)
open V19SlotProofCompare (cost)
open V19SlotProofFinish (CoarseBits AcceptBit block coarseExact)
open V19SlotProofReport (state)
open V19SlotProofFinalController (Pair Terminal program)
open V19RecordProofKit (Kit)
open V19GaugeProof.Emit (cellCode cellDecode cell_inverse Decoder)
open SourceStopExecution.Recorder (Record)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false


open V19AdaptiveProofTrialData (Device Built Tagged)
open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofJoin V19RoutineProofMul V19RoutineProofBit
open V19RoutineProofRelease V19RoutineProofGrowth V19RoutineProofLoop
open V19RoutineProofTable (Given)
open V19RoutineProofSum (numEq)
open V19CircuitProofTable (index lift room)
open V19ResponderProofData (Access Serves)
open V19CircuitProofPacket (cat)
open V19DecodeProofList (Commands)
open V19GateStream (rawStep encodeStep)
open V19FlowProofSpec (record)


open V19ResponderProofLabel (code width)
open V19FinishProof (Controller)
open V19SlotProofFinalServe (Testable)
open V19PickProofCodec (save)
open V19FiniteGateSet (basis)
open NativeIHSource (Choice)

variable {X : Type} {r p j g k T m l s n b t fuel sites : X → ℕ} {u : X → Word}
    {A : ∀ x, Table (p x) (j x) (g x) (k x) (T x) (m x) (l x) (s x) (n x) (b x) (t x) (fuel x)}

abbrev Num (r : X → ℕ) (u : X → Word) (f : X → ℕ) := Computes r u (digits f)
abbrev printed (n b : ℕ) (z : V19ResponderProofLabel.Reading n b) := List.ofFn (code n b z)

structure Inputs (r : X → ℕ) (u : X → Word)
    (A : ∀ x, Table (p x) (j x) (g x) (k x) (T x) (m x) (l x) (s x) (n x) (b x) (t x) (fuel x)) :
    Prop where
  fit : Fits r u
  bits : Num r u n
  sender : Num r u p
  trial : Num r u j
  meter : Num r u g
  limit : Num r u k
  count : Num r u T
  padded : Num r u m
  stop : Num r u (fun x => (A x).positionBits)
  slot : Num r u (fun x => (A x).slotBits)
  seed : Num r u s
  clock : Num r u t
  fuel : Num r u fuel
  width : Num r u (fun x => width (n x) (b x))
  score : Num r u (fun x => (A x).score.val)
  first : Num r u (fun x => (A x).first.val)

  estimate : Serves r u (fun x => (A x).estimate.plan) t (fun _ => V19MotionProof.label)
  entries : ∀ {Y : Type} {w : Y → ℕ} {v : Y → Word} (a : Y → X)
      (e : ∀ i, Fin (l (a i))) (c : ∀ i, Fin (m (a i))) (z : ∀ i, Fin (2^s (a i))),
    Access r u w v a → Num w v (fun i => (e i).val) → Num w v (fun i => (c i).val) →
    Computes w v (fun i => List.ofFn ((basis _).symm (z i))) →
    Built w v (fun i => ((A (a i)).entry (e i) (c i) (z i)).D) ∧
    Built w v (fun i => ((A (a i)).entry (e i) (c i) (z i)).E)

variable (H : Inputs r u A)
include H

theorem Inputs.whole :
    Num r u (fun x => widthAll (p x) (j x) (g x)) :=
  plus H.fit (plus H.fit (plus H.fit H.sender H.trial) (number H.fit 2))
    (plus H.fit H.meter (number H.fit 2))

theorem Inputs.available : Available (fun x => (A x).build) r u := by
  refine ⟨H.whole,H.limit,H.count,H.padded,H.stop,H.slot,H.seed,H.clock,
    cycle_time H.fit H.fuel,H.estimate,?_⟩
  intro Y w v a e c z G B C Z
  obtain ⟨L,R⟩ := H.entries a e c z G B C Z
  have D := fields_programs (P := fun i => (A (a i)).entry (e i) (c i) (z i))
    (code := fun i => code (n (a i)) (b (a i)))
    (decode := fun i => V19ResponderProofLabel.decode (n (a i)) (b (a i)))
    G.fit (G.get H.sender) (G.get H.trial) (G.get H.meter) (G.get H.limit) (G.get H.width)
    L R (Emit.record_decoder (G.get H.width))
  exact source_serves G.fit (G.get H.limit) (G.get H.fuel) D

theorem Inputs.control
    (test : Testable r u (fun x => printed (n x) (b x)) (fun x => (A x).target)) :
    Controller (fun x => (A x).scheme) (fun x => (A x).build) r u := by
  let last := fun x => (A x).entry (A x).score (A x).first 0
  obtain ⟨D,E⟩ := H.entries id (fun x => (A x).score) (fun x => (A x).first)
    (fun _ => 0) (Access.same H.fit) H.score H.first (V19SourceDeviceProof.zero_bits H.fit H.seed)
  have endP := fields_programs (P := last) (code := fun x => code (n x) (b x))
    (decode := fun x => V19ResponderProofLabel.decode (n x) (b x))
    H.fit H.sender H.trial H.meter H.limit H.width D E (Emit.record_decoder H.width)
  refine V19SlotProofFinalController.generated (S := fun x => (A x).pair)
    (A := fun x => (A x).build)
    H.fit H.available H.bits H.fuel test endP
    (witness_decoder (P := last) (code := fun x => code (n x) (b x))
      (decode := fun x => V19ResponderProofLabel.decode (n x) (b x)) D H.sender H.width H.bits) ?_
  intro Y w v a e c z G B C Z
  obtain ⟨L,R⟩ := H.entries a e c z G B C Z
  let entry := fun i => (A (a i)).entry (e i) (c i) (z i)
  let f := fun i => code (n (a i)) (b (a i))
  let d := fun i => V19ResponderProofLabel.decode (n (a i)) (b (a i))
  exact ⟨fields_programs (P := entry) (code := f) (decode := d)
      G.fit (G.get H.sender) (G.get H.trial) (G.get H.meter) (G.get H.limit) (G.get H.width)
      L R (Emit.record_decoder (G.get H.width)),
    witness_decoder (P := entry) (code := f) (decode := d) L
      (G.get H.sender) (G.get H.width) (G.get H.bits)⟩

theorem Inputs.serves
    (test : Testable r u (fun x => printed (n x) (b x)) (fun x => (A x).target))
    (pick : ∀ x, Choice (T x) (sites x) (m x))
    (encoded : Computes r u (fun x => save (pick x))) :
    Serves r u (fun x => (A x).run (pick x)) (fun x => ticks (T x) (t x) (fuel x))
      (fun _ => record) :=
  (H.control test).serves (pick := pick) H.fit encoded

end
end OwfCommit.V19FinalProof
