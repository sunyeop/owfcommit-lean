import V19GaugeProofSpan

/-! The two gate sequences around each blank-workspace check are
uniform from the unmodified coherent instruction streams. -/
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


open V19SlotProofLayout (wires wires_nodup)
open V19SlotProofGate (circuit budget)
open V19SlotProofBuild (primary additional firstRun secondRun)
open V19SlotProofNested (leading cross)
open V19SlotProofCompare (allWires all_distinct)
open V19ReadProofReverse (inverse inverse_map)
open V19RoutineProofSum (testLt)

variable {p j k : X → ℕ}

def suffix (p j : ℕ) : Fin j ↪ Fin (p+j) where
  toFun := Fin.natAdd p
  inj' := fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

theorem controlled {W : ∀ i, V19OpeningControlledGate.Word (p i+j i)}
    (fit : Fits r u) (P : Computes r u (digits p)) (J : Computes r u (digits j))
    (C : Commands r u (fun i => (W i).map rawStep)) :
    Commands r u (fun i => (circuit (W i) (wires_nodup (p i) (j i))).map rawStep) := by
  have F := V19SelectProofControl.emit fit (plus fit P J) C
  have T := emit_affine (s := fun i => suffix (p i) (j i)) fit (plus fit P J) J P
    (fun _ _ => rfl)
  apply (concatenate fit (concatenate fit (inverse fit F) T) F).output
  intro i
  simp only [circuit,V19SlotProofSwap.conjugate,V19SlotProofSwap.controlled,List.map_append,
    SimulatorCost.backward,inverse_map]
  rfl

theorem front_serves {W : ∀ i, V19OpeningControlledGate.Word (p i+j i)}
    (time : ∀ i, budget (W i) (wires (p i) (j i)) ≤ m i) (fit : Fits r u)
    (P : Computes r u (digits p)) (J : Computes r u (digits j))
    (K : Computes r u (digits k)) (C : Commands r u (fun i => (W i).map rawStep)) :
    Serves r u (fun i => (firstRun (p i) (j i) (k i) (W i) (time i)).plan)
      (fun _ => 1) unitCode := by
  have N := plus fit (plus fit P J) (number fit 2)
  have Q := plus fit N (plus fit K (number fit 2))
  apply bare_serves (W := fun i => primary (p i) (j i) (k i) (W i))
    (fun i => (V19SlotProofBuild.primary_cost (W i)).trans (time i))
  exact V19WireProofCommands.commands (fun i => leading (p i+j i+2) (k i))
    (fun i => circuit (W i) (wires_nodup (p i) (j i))) fit N Q
    (index fit N) (controlled fit P J C)

theorem back_serves {W : ∀ i, V19OpeningControlledGate.Word (p i+k i)}
    (time : ∀ i, budget (W i) (wires (p i) (k i)) ≤ m i) (fit : Fits r u)
    (P : Computes r u (digits p)) (J : Computes r u (digits j))
    (K : Computes r u (digits k)) (C : Commands r u (fun i => (W i).map rawStep)) :
    Serves r u (fun i => (secondRun (p i) (j i) (k i) (W i) (time i)).plan)
      (fun _ => 1) unitCode := by
  have L := plus fit J (number fit 2)
  have N := plus fit (plus fit P K) (number fit 2)
  have Q := plus fit (plus fit (plus fit P J) (number fit 2)) (plus fit K (number fit 2))
  have h := room fit N
  have I := index fit N
  have E : Routed r u (fun i => cross (p i) (j i) (k i)) :=
    testLt h I (lift fit N P) I (plus h I (lift fit N L))
  apply bare_serves (W := fun i => additional (p i) (j i) (k i) (W i))
    (fun i => (V19SlotProofBuild.additional_cost (W i)).trans (time i))
  exact V19WireProofCommands.commands (fun i => cross (p i) (j i) (k i))
    (fun i => circuit (W i) (wires_nodup (p i) (k i))) fit N Q E (controlled fit P K C)

end
end OwfCommit.V19GaugeProof.Emit
