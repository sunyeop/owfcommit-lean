import V19ScheduleProofLoop

/-! The fixed controller and its slot count are computable on the public
round scale. The successful output law is V19ScheduleProofSchedule.matched. -/
namespace OwfCommit.V19ScheduleProofEndpoint

open GuessCircuitCost (Round)
open V19StackProofCode (Word)
open V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofJoin V19RoutineProofMul
open V19RoutineProofLoop (Range)
open V19HonestProofCases (Bit)
open V19AdaptiveVerifierProgram (Program)
open V19DecodeProofLoad (gatesOf)
open V19DecodeProofList (Commands)
open V19ScheduleProofPlan (bytes)
open V19ScheduleProofControl
open V19PublicKey (Index)
open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)
open V19DrawProofBits (width)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 2400
attribute [local irreducible] V19Grid.schedule

open V19ScheduleProofMemory (encode Memory)
open V19ScheduleProofSchedule (draw schedule)

open V19RoundProofInput (Term roomFor)
open V19QueryProofDraw (Available)
open V19HonestProofWire (Implementation)

theorem slotWidth (A : Program) : Term (slot A) :=
  V19ScheduleProofLoop.time (J := id) A roomFor (self _) (identity _ _)

abbrev Computable (Q : BitProtocol) (A : Program) {X : Type} (r : X → ℕ) (u : X → Word)
    (J : X → Round) (v : ∀ x, Bits (width Q (J x).n (J x).h))
    (hist : ∀ x, List (Bits (slot A (J x)))) :=
  Commands r u (fun x => gatesOf ((schedule A Q (J x) (v x)).word (hist x))) ∧
  Bit r u (fun x => (schedule A Q (J x) (v x)).accept (hist x))

section General
variable {Q : BitProtocol} {X : Type} {r : X → ℕ} {u : X → Word} {J : X → Round}
    (A : Program) {v : ∀ x, Bits (width Q (J x).n (J x).h)}
    {hist : ∀ x, List (Bits (slot A (J x)))}

theorem realize (E : Implementation Q) (input : Fits r u)
    (scale : Poly r (fun x => (J x).size))
    (R : Computes r u (fun x => V19RoundInput.input (J x)))
    (V : Computes r u (fun x => List.ofFn (v x)))
    (B : Computes r u (fun x => bytes (hist x)))
    (K : Computes r u (digits fun x => (hist x).length))
    (C : Computes r u (digits fun x => Q.senderCoins (J x).n))
    (L : Computes r u (digits fun x => Q.rounds (J x).n))
    (space : Fits (fun i : Range (fun x => (hist x).length) => r i.1)
      (fun i => encode (replay A (draw Q (J i.1) (v i.1)) ((hist i.1).take i.2.val)))) :
    Computable Q A r u J v hist := by
  let D := fun x => draw Q (J x) (v x)
  let s := fun x => replay A (D x) (hist x)
  have N := V19DrawProofCompute.compute_entries input
    (R.compose (f := J) V19RoundProofInput.vertices scale)
  have T := V19QueryProofDraw.extract (P := Q) (J := J) (v := v) input scale R C V
  have S : Memory r u s := V19ScheduleProofLoop.run (D := D) (hist := hist)
    A E input scale R T N L B K space
  exact ⟨V19ScheduleProofStep.gates (D := D) (s := s) A E input scale R T S N L,
    V19ScheduleProofMemory.accept (D := D) (s := s) input S T.guess⟩
end General

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}

theorem count (f : FunctionFamily d) (C : Code I) (W : WidthCode d) :
    Term (steps (V19PublicTheorem.protocol I.wire f)) := by
  have K := V19HonestProofPrograms.build f C W roomFor V19RoundProofInput.parameter
  have E := V19DrawProofCompute.compute_entries roomFor V19RoundProofInput.vertices
  exact plus roomFor (times roomFor E (plus roomFor K.total (number roomFor 1))) (number roomFor 2)

variable {X : Type} {r : X → ℕ} {u : X → Word} {J : X → Round}
    (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (A : Program)
    {v : ∀ x, Bits (width (V19PublicTheorem.protocol I.wire f) (J x).n (J x).h)}
    {hist : ∀ x, List (Bits (slot A (J x)))}

include hf C W in
/-- The same algorithms work at every prefix, including histories that would
not be measured by a physical execution. Use the command list before the
last slot and the success test after the last slot. -/
theorem controller (input : Fits r u) (scale : Poly r (fun x => (J x).size))
    (R : Computes r u (fun x => V19RoundInput.input (J x)))
    (V : Computes r u (fun x => List.ofFn (v x)))
    (B : Computes r u (fun x => bytes (hist x)))
    (K : Computes r u (digits fun x => (hist x).length)) :
    Computable (V19PublicTheorem.protocol I.wire f) A r u J v hist := by
  have L := V19HonestProofPrograms.build f C W input
    (R.compose (f := J) V19RoundProofInput.parameter scale)
  let p := fun i : Range (fun x => (hist x).length) => i.1
  have space := V19ScheduleProofSpace.fits (J := fun i => J (p i)) hf C W A
    (fun i => draw (V19PublicTheorem.protocol I.wire f) (J (p i)) (v (p i))) (fun i => (hist (p i)).take i.2.val)
    (scale.restrict p)
  exact realize (Q := V19PublicTheorem.protocol I.wire f) (J := J) (v := v) (hist := hist) A
    (V19HonestProofEndpoint.machine hf C W).code input scale R V B K L.sendCoins L.total space

end
end OwfCommit.V19ScheduleProofEndpoint
