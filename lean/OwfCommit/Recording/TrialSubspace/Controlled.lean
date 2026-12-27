import OwfCommit.Recording.TrialSubspace.Span

/-! The two gate sequences around each blank-workspace check are
uniform from the unmodified coherent instruction streams. -/
namespace OwfCommit.TrialSubspace.Emit

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin WordAlgorithmMul
open WordAlgorithmFlush WordAlgorithmRelease WordAlgorithmChoose
open WordAlgorithmPredicate (branch)
open WordAlgorithmSum (numEq)
open MeasuredProgramPlan (Plan)
open ResponseSamplerData (Serves Access Slots)
open ResponseSamplerLocal (bind constant)
open ResponseSamplerCompose (thenDo transform fixed)
open ResponseSamplerLoop (loop atTick Iterate)
open VerifierInputLoad (gatesOf)
open VerifierInputList (Commands)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false


open ClassicalInteraction FiniteGateSet FiniteFlagPhase SZKPhaseToggle
open WordAlgorithmSub WordAlgorithmLoop WordAlgorithmBit
open WordAlgorithmList (concatenate)
open WordAlgorithmTable (Given)
open WordAlgorithmSequence (serial)
open GateArithmeticTable (room lift index)
open GateStream (rawStep encodeStep)
open VerifierInputLoad (instructions cast_raw)
open GateStreamCodeCommands (x cnot one)
open OpeningNativeControl (enableWire scratchWire dataWire)

variable {X : Type} {r n q m : X → ℕ} {u : X → Word}
    {s : ∀ i, Fin (n i) ↪ Fin (q i)}


open TrialWireLayout (wires wires_nodup)
open TrialWireGate (circuit budget)
open TrialWireBuild (primary additional firstRun secondRun)
open TrialWireNested (leading cross)
open TrialWireCompare (allWires all_distinct)
open InstructionReaderReverse (inverse inverse_map)
open WordAlgorithmSum (testLt)

variable {p j k : X → ℕ}

def suffix (p j : ℕ) : Fin j ↪ Fin (p+j) where
  toFun := Fin.natAdd p
  inj' := fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

theorem controlled {W : ∀ i, OpeningControlledGate.Word (p i+j i)}
    (fit : Fits r u) (P : Computes r u (digits p)) (J : Computes r u (digits j))
    (C : Commands r u (fun i => (W i).map rawStep)) :
    Commands r u (fun i => (circuit (W i) (wires_nodup (p i) (j i))).map rawStep) := by
  have F := GateStreamCodeControl.emit fit (plus fit P J) C
  have T := emit_affine (s := fun i => suffix (p i) (j i)) fit (plus fit P J) J P
    (fun _ _ => rfl)
  apply (concatenate fit (concatenate fit (inverse fit F) T) F).output
  intro i
  simp only [circuit,TrialWireSwap.conjugate,TrialWireSwap.controlled,List.map_append,
    SimulatorCost.backward,inverse_map]
  rfl

theorem front_serves {W : ∀ i, OpeningControlledGate.Word (p i+j i)}
    (time : ∀ i, budget (W i) (wires (p i) (j i)) ≤ m i) (fit : Fits r u)
    (P : Computes r u (digits p)) (J : Computes r u (digits j))
    (K : Computes r u (digits k)) (C : Commands r u (fun i => (W i).map rawStep)) :
    Serves r u (fun i => (firstRun (p i) (j i) (k i) (W i) (time i)).plan)
      (fun _ => 1) unitCode := by
  have N := plus fit (plus fit P J) (number fit 2)
  have Q := plus fit N (plus fit K (number fit 2))
  apply bare_serves (W := fun i => primary (p i) (j i) (k i) (W i))
    (fun i => (TrialWireBuild.primary_cost (W i)).trans (time i))
  exact CircuitWiringCommands.commands (fun i => leading (p i+j i+2) (k i))
    (fun i => circuit (W i) (wires_nodup (p i) (j i))) fit N Q
    (index fit N) (controlled fit P J C)

theorem back_serves {W : ∀ i, OpeningControlledGate.Word (p i+k i)}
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
    (fun i => (TrialWireBuild.additional_cost (W i)).trans (time i))
  exact CircuitWiringCommands.commands (fun i => cross (p i) (j i) (k i))
    (fun i => circuit (W i) (wires_nodup (p i) (k i))) fit N Q E (controlled fit P K C)

end
end OwfCommit.TrialSubspace.Emit
