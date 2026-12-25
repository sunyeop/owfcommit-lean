import V19GaugeProofServes
import V19SlotProofFinish
import V19BridgeProofExchange
import V19BootProofTape
import V19WireProofCommands

/-! Uniform generation of reversible workspace reads and resets. -/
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


open V19SlotProofReport (Code word short)
open V19SlotProofCopy (copy readRun eraseRun)

abbrev Routed (r : X → ℕ) (u : X → Word) (s : ∀ i, Fin (n i) ↪ Fin (q i)) :=
  Given r u n (fun i l => V19StackProofUnary.ones ((s i) l).val)

theorem copy_code (fit : Fits r u) (Q : Computes r u (digits q))
    (N : Computes r u (digits n)) (S : Routed r u s) :
    Commands r u (fun i => (reversibleWord (copy (s i))).map rawStep) := by
  have h := room fit N
  have C := cnot h (f := fun _ => false) (literal h [false])
    (a := fun i : Range n => (s i.1 i.2).val) S (plus h (lift fit N Q) (index fit N))
  have T := V19RoutineProofData.vector (e := fun _ => encodeStep)
    (b := fun i j => (⟨.cnot (s i j).val (q i + j.val),false⟩ : RawStep)) fit N C
  apply T.output
  intro i
  simp only [reversibleWord, copy, V19SlotProofCopy.layer, List.map_map,List.ofFn_eq_map]
  rfl

theorem clear_code (fit : Fits r u) (Q : Computes r u (digits q))
    (N : Computes r u (digits n)) (S : Routed r u s) :
    Commands r u (fun i => (reversibleWord (V19SlotProofCopy.clear (s i))).map rawStep) := by
  have h := room fit N
  have C := cnot h (f := fun _ => false) (literal h [false])
    (b := fun i : Range n => (s i.1 i.2).val) (plus h (lift fit N Q) (index fit N)) S
  have T := V19RoutineProofData.vector (e := fun _ => encodeStep)
    (b := fun i j => (⟨.cnot (q i + j.val) (s i j).val,false⟩ : RawStep)) fit N C
  apply T.output
  intro i
  simp only [reversibleWord, V19SlotProofCopy.clear, V19SlotProofCopy.layer,
    List.map_map,List.ofFn_eq_map]
  rfl

variable {Z : X → Type} {enc : ∀ i, Z i → Word}

def Decoder (r : X → ℕ) (u : X → Word) (decode : ∀ i, Bits (n i) → Z i)
    (enc : ∀ i, Z i → Word) : Prop :=
  ∀ {Y : Type} {t : Y → ℕ} {v : Y → Word} (a : Y → X) (w : ∀ y, Bits (n (a y))),
    Access r u t v a → Computes t v (fun y => List.ofFn (w y)) →
    Computes t v (fun y => enc (a y) (decode (a y) (w y)))

private theorem report_raw {q n : ℕ} (L : Code q n) :
    instructions (word L) = (reversibleWord L).map rawStep :=
  cast_raw (pow_add 2 q n) (reversibleWord L)

private theorem bare_raw {q : ℕ} (W : V19OpeningControlledGate.Word q) :
    instructions (V19SlotProofPlan.bare W) = W.map rawStep :=
  cast_raw (by simp : 2^q = 2^q * 2^0) W

theorem bare_serves {W : ∀ i, V19OpeningControlledGate.Word (q i)}
    (time : ∀ i, (W i).length ≤ m i) (C : Commands r u (fun i => (W i).map rawStep)) :
    Serves r u (fun i => (V19SlotProofPlan.schedule (W i) (time i)).plan)
      (fun _ => 1) unitCode where
  command := by
    intro Y t v a h G _ _
    apply (G.get C).output
    intro i
    exact congrArg (serial encodeStep) (bare_raw (W (a i))).symm
  output _ _ G _ _ := literal G.fit []

open V19RoutineProofSlice (take)
open V19CircuitProofPacket (cat)
open V19BootProofTape (bytes_head padded)
open V19ScheduleProofPlan (pad)

theorem report_serves {L : ∀ i, Code (q i) (n i)} {decode : ∀ i, Bits (n i) → Z i}
    (M : Computes r u (digits m)) (N : Computes r u (digits n))
    (time : ∀ i, Short (m i) (word (L i)))
    (C : Commands r u (fun i => (reversibleWord (L i)).map rawStep))
    (A : Decoder r u decode enc) :
    Serves r u (fun i => (step (word (L i)) (time i) (decode i)).plan)
      (fun _ => 1) enc where
  command := by
    intro Y t v a h G _ _
    apply (G.get C).output
    intro i
    exact congrArg (serial encodeStep) (report_raw (L (a i))).symm
  output := by
    intro Y t v a h G R _
    have width := G.get M
    have count := G.get N
    have B := (take G.fit (cat G.fit R.data (uniformBits G.fit width false)) width).output
      (w := fun i => List.ofFn ((h i).headD fun _ => false)) (fun _ => bytes_head _)
    exact A a (fun i => pad (n (a i)) ((h i).headD fun _ => false)) G
      ((take G.fit (cat G.fit B (uniformBits G.fit count false)) count).output
        fun _ => padded _ _)

theorem read_serves {decode : ∀ i, Bits (n i) → Z i} (time : ∀ i, n i ≤ m i)
    (fit : Fits r u) (Q : Computes r u (digits q)) (N : Computes r u (digits n))
    (M : Computes r u (digits m)) (S : Routed r u s) (A : Decoder r u decode enc) :
    Serves r u (fun i => (readRun (s i) (decode i) (time i)).plan) (fun _ => 1) enc :=
  report_serves (L := fun i => copy (s i)) M N
    (fun i => short _ (time i) ((V19SlotProofCopy.copy_length _).trans_le (time i)))
    (copy_code fit Q N S) A

theorem erase_serves (time : ∀ i, 2*n i ≤ m i)
    (fit : Fits r u) (Q : Computes r u (digits q)) (N : Computes r u (digits n))
    (M : Computes r u (digits m)) (S : Routed r u s) :
    Serves r u (fun i => (eraseRun (s i) (time i)).plan) (fun _ => 1) unitCode := by
  let L := fun i => copy (s i) ++ V19SlotProofCopy.clear (s i)
  have C : Commands r u (fun i => (reversibleWord (L i)).map rawStep) := by
    simp only [L,reversibleWord,List.map_append]
    exact concatenate fit (copy_code fit Q N S) (clear_code fit Q N S)
  have h (i) : Short (m i) (word (L i)) := by
    have b := time i
    apply short _ (by omega)
    unfold L
    rw [List.length_append, V19SlotProofCopy.copy_length,
      V19SlotProofCopy.clear_length]
    omega
  exact report_serves (L := L) (decode := fun _ _ => ()) M N h C (fun _ _ G _ => literal G.fit [])

theorem first_decoder :
    Decoder r u (fun i : X => fun a : Bits (n i + 1) => a 0) bitCode := by
  intro Y t v a w G B
  apply (take G.fit B (number G.fit 1)).output
  intro i
  simp [List.ofFn_succ,bitCode]

end
end OwfCommit.V19GaugeProof.Emit
