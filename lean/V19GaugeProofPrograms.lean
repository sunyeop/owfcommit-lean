import V19GaugeProofMake
import V19GaugeProofToggle
import V19GaugeProofControlled

/-! All nine elementary programs of the active-slot controller use only
the given coherent instruction streams, wire addresses and label codec. -/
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

open V19SlotProofLayout (wires)
open V19SlotProofGate (budget)
open V19SlotProofCompare (cost)
open V19SlotProofFinish (block bit watched pattern)
open V19SlotProofSpans (front back)
open V19CircuitProofPacket (cat)

variable {p j k base : X → ℕ} {Z : X → Type}
    {code : ∀ i, Z i ↪ Bits (n i)} {decode : ∀ i, Bits (n i) → Z i}
    {wire : ∀ i, Fin (n i) ↪ Fin (j i)} {a : ∀ i, Fin (k i)}
    {W : ∀ i, V19OpeningControlledGate.Word (p i+j i)}
    {A : ∀ i, V19OpeningControlledGate.Word (p i+k i)}

theorem programs
    (timeJ : ∀ i, budget (W i) (wires (p i) (j i)) ≤ m i)
    (timeE : ∀ i, budget (A i) (wires (p i) (k i)) ≤ m i)
    (freeJ : ∀ i, 2*(j i+2) ≤ m i) (freeE : ∀ i, 2*(k i+2) ≤ m i)
    (time : ∀ i, cost (n i+1) ≤ m i)
    (fit : Fits r u) (P : Computes r u (digits p)) (J : Computes r u (digits j))
    (K : Computes r u (digits k)) (M : Computes r u (digits m)) (N : Computes r u (digits n))
    (B : Computes r u (digits base)) (L : ∀ i, base i + n i ≤ j i)
    (addr : ∀ i b, (wire i b).val = base i + b.val)
    (flag : Computes r u (digits fun i => (a i).val))
    (F : Commands r u (fun i => (W i).map rawStep)) (G : Commands r u (fun i => (A i).map rawStep))
    (D : Decoder r u decode (fun i z => List.ofFn (code i z))) :
    Programs r u (fun i => make (code i) (decode i) (wire i) (a i) (W i) (A i)
      (timeJ i) (timeE i) (freeJ i) (freeE i) (time i)) (fun i z => List.ofFn (code i z)) := by
  have two := number fit 2
  have one := number fit 1
  have low := plus fit (plus fit P J) two
  have total := plus fit low (plus fit K two)
  have blockBase := plus fit P B
  have T := front_serves timeJ fit P J K F
  have U := back_serves timeE fit P J K G
  have small (i) : n i ≤ m i := by
    have e := time i
    unfold cost at e
    omega
  have space (i) : 2 ≤ m i := by have h := freeJ i; omega
  have R : Routed r u (fun i => block (p i) (k i) (wire i)) := by
    apply affine fit N blockBase
    intro i b
    change p i + (wire i b).val = _
    rw [addr,Nat.add_assoc]
  have S : Routed r u (fun i => bit (p i) (j i) (a i)) := by
    apply affine fit one (plus fit low flag)
    intro i b
    have e : b.val = 0 := by omega
    rw [e]
    rfl
  refine ⟨T, read_serves small fit total N M R D, U, ?_, T, ?_, T, ?_, ?_⟩
  · exact read_serves (fun i => (show 1 ≤ 2 by decide).trans (space i)) fit total one M S
      (first_decoder (n := fun _ => 0))
  · intro Y t v e z H Z
    have pat : Computes t v (fun y => List.ofFn (pattern (code (e y) (z y)))) := by
      apply (cat H.fit (literal H.fit [false]) Z).output
      intro y
      simp [List.ofFn_succ,pattern]
    refine check_head (c := fun y => watched (p (e y)) (k (e y)) (wire (e y)))
      (fun y => time (e y)) (fun y => space (e y)) H.fit (H.get total) (H.get N)
      (H.get M) (H.get (plus fit low K)) (H.get blockBase) ?_ ?_ ?_ pat
    · intro y
      rfl
    · intro y b
      simp only [watched,Function.Embedding.coeFn_mk,Fin.cons_succ]
      change p (e y) + (wire (e y) b).val = _
      rw [addr,Nat.add_assoc]
    · intro y
      have h := L (e y)
      change p (e y) + base (e y) + n (e y) ≤ p (e y) + j (e y) + 2 + (k (e y) + 2)
      omega
  · exact erase_serves (s := fun i => back (p i) (j i) (k i))
      freeE fit total (plus fit K two) M (affine fit (plus fit K two) low (fun _ _ => rfl))
  · exact erase_serves (s := fun i => front (p i) (j i) (k i))
      freeJ fit total (plus fit J two) M (affine fit (plus fit J two) P (fun _ _ => rfl))

end
end OwfCommit.V19GaugeProof.Emit
