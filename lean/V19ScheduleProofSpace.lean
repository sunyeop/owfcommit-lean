import V19ScheduleProofMemory
import V19ScheduleProofTraffic

/-! Every reachable replay state fits the same polynomial in the public round
size. This remains true for arbitrary histories of the padded environment. -/
namespace OwfCommit.V19ScheduleProofSpace

open ClassicalInteraction GuessCircuitCost HamiltonianProtocol MatrixGuess
open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofPacket (cat)
open V19HonestProofBits (len)
open V19RoutineProofPredicate (Checks branch natEq natLt iteWord transfer)
open V19RoutineProofSum (numEq)
open V19RoutineProofEqual (words)
open V19RoutineProofScan (wrap project)
open V19RoutineProofSequence (serial Data)
open V19RoutineProofTrace (record)
open V19RoutineProofFind (Found tag present recover)
open V19HonestProofCases (Bit byTest casesOf defaultCase flag)
open V19AdaptiveVerifierProgram (History request Program challengeBit)
open V19AdaptiveVerifierQuery (Phase Query)
open V19DecodeProofEndpoint (loaded observed)
open V19DecodeProofLoad (Description gatesOf)
open V19DecodeProofList (Commands)
open V19DecodeProofReport (save)
open V19FiniteGateSet (basis)
open V19ScheduleProofPlan (Plan pad bytes)
open V19ScheduleProofControl
open V19QueryProofWire (phase)
open V19QueryProofHistory (Stored)
open V19PublicKey (Index)
open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)
open V19DrawProofBits (width)
open GraphWire (frame)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 2400
attribute [local irreducible] V19Grid.schedule

open V19ScheduleProofMemory (encode Fields Memory fields store)
open V19ScheduleProofObserve (answer)
open V19ScheduleProofSchedule (draw schedule)

open V19ScheduleProofTraffic (budget Within)
open V19QueryProofSize (traceLimit limit traceBound)

def bound (h U B L : ℕ) :=
  (entries h + 2) + (2 * limit h U B L + 1 + (2 * traceLimit U B L + 1 + 2)) + 1

theorem capacity {J : Round} {U B L : ℕ} {s : State J} (w : Within U B L s) :
    (encode s).length ≤ bound J.h U B L := by
  have K := V19QueryProofSize.bound s.saved (fun e => (w.saved.small e).length)
    (fun e => (w.saved.small e).widths) w.saved.failure
  have T := traceBound s.current w.current.length w.current.widths
  have C := w.cursor
  have R : (tag answer s.result).length ≤ 2 := by cases s.result <;> simp [tag,answer]
  simp only [encode,pack_len,List.length_append,GraphWire.frame_length,bound]
  omega

variable {X : Type} {r h U B L : X → ℕ} {u : X → Word} {J : X → Round}

theorem polynomial (e : Poly r (fun x => entries (h x))) (a : Poly r U) (b : Poly r B)
    (c : Poly r L) : Poly r (fun x => bound (h x) (U x) (B x) (L x)) := by
  have H := ((const r 2).mul (V19QueryProofSize.poly e a b c)).add (const r 1)
  have T := ((const r 2).mul (V19QueryProofSize.tracePoly a b c)).add (const r 1)
  exact ((e.add (const r 2)).add (H.add (T.add (const r 2)))).add (const r 1)

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}

local notation "P" => V19PublicTheorem.protocol I.wire f

theorem fits (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (A : Program) (D : ∀ x, Draw P (J x))
    (hist : ∀ x, List (Bits (slot A (J x)))) (scale : Poly r (fun x => (J x).size)) :
    Fits r (fun x => encode (replay A (D x) (hist x))) := by
  obtain ⟨V,v,guard⟩ := V19ScheduleProofTraffic.guard hf C W
  have K : Poly r (fun x => (J x).n) :=
    ((size V19RoundProofInput.roomFor V19RoundProofInput.parameter).restrict J).raise scale
  have E : Poly r (fun x => entries (J x).h) :=
    ((size V19RoundProofInput.roomFor (V19DrawProofCompute.compute_entries
      V19RoundProofInput.roomFor V19RoundProofInput.vertices)).restrict J).raise scale
  have S := (V19HonestProofEndpoint.machine hf C W).scale.rounds
  have B : Poly r (fun x => budget A (J x)) := scale.fuel (V19UniformSender.observer A)
  have L : Poly r (fun x => (P).rounds (J x).n) := (S.restrict (fun x => (J x).n)).raise K
  have U₀ : Poly r (fun x => V (J x).n) := (v.restrict (fun x => (J x).n)).raise K
  exact (polynomial E U₀ B L).mono fun x =>
    capacity (V19ScheduleProofTraffic.history A (D x) (guard _) (hist x))

end
end OwfCommit.V19ScheduleProofSpace

