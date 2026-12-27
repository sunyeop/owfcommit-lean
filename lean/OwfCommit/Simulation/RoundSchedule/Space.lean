import OwfCommit.Simulation.RoundSchedule.Memory
import OwfCommit.Simulation.RoundSchedule.Traffic

/-! Every reachable replay state fits the same polynomial in the public round
size. This remains true for arbitrary histories of the padded environment. -/
namespace OwfCommit.RoundScheduleSpace

open ClassicalInteraction GuessCircuitCost HamiltonianProtocol MatrixGuess
open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticPacket (cat)
open HonestImplementationBits (len)
open WordAlgorithmPredicate (Checks branch natEq natLt iteWord transfer)
open WordAlgorithmSum (numEq)
open WordAlgorithmEqual (words)
open WordAlgorithmScan (wrap project)
open WordAlgorithmSequence (serial Data)
open WordAlgorithmTrace (record)
open WordAlgorithmFind (Found tag present recover)
open HonestImplementationCases (Bit byTest casesOf defaultCase flag)
open AdaptiveVerifierProgram (History request Program challengeBit)
open AdaptiveVerifierQuery (Phase Query)
open VerifierInputEndpoint (loaded observed)
open VerifierInputLoad (Description gatesOf)
open VerifierInputList (Commands)
open VerifierInputReport (save)
open FiniteGateSet (basis)
open RoundSchedulePlan (Plan pad bytes)
open RoundScheduleControl
open VerifierQueryWire (phase)
open VerifierQueryHistory (Stored)
open PublicHashKey (Index)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open SimulatorCoinsBits (width)
open GraphWire (frame)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 2400
attribute [local irreducible] ProtocolGrid.schedule

open RoundScheduleMemory (encode Fields Memory fields store)
open RoundScheduleObserve (answer)
open RoundSchedule (draw schedule)

open RoundScheduleTraffic (budget Within)
open VerifierQuerySize (traceLimit limit traceBound)

def bound (h U B L : ℕ) :=
  (entries h + 2) + (2 * limit h U B L + 1 + (2 * traceLimit U B L + 1 + 2)) + 1

theorem capacity {J : Round} {U B L : ℕ} {s : State J} (w : Within U B L s) :
    (encode s).length ≤ bound J.h U B L := by
  have K := VerifierQuerySize.bound s.saved (fun e => (w.saved.small e).length)
    (fun e => (w.saved.small e).widths) w.saved.failure
  have T := traceBound s.current w.current.length w.current.widths
  have C := w.cursor
  have R : (tag answer s.result).length ≤ 2 := by cases s.result <;> simp [tag,answer]
  simp only [encode,pack_len,List.length_append,GraphWire.frame_length,bound]
  omega

variable {X : Type} {r h U B L : X → ℕ} {u : X → Word} {J : X → Round}

theorem polynomial (e : Poly r (fun x => entries (h x))) (a : Poly r U) (b : Poly r B)
    (c : Poly r L) : Poly r (fun x => bound (h x) (U x) (B x) (L x)) := by
  have H := ((const r 2).mul (VerifierQuerySize.poly e a b c)).add (const r 1)
  have T := ((const r 2).mul (VerifierQuerySize.tracePoly a b c)).add (const r 1)
  exact ((e.add (const r 2)).add (H.add (T.add (const r 2)))).add (const r 1)

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}

local notation "P" => PublicTheorem.protocol I.wire f

theorem fits (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (A : Program) (D : ∀ x, Draw P (J x))
    (hist : ∀ x, List (Bits (slot A (J x)))) (scale : Poly r (fun x => (J x).size)) :
    Fits r (fun x => encode (replay A (D x) (hist x))) := by
  obtain ⟨V,v,guard⟩ := RoundScheduleTraffic.guard hf C W
  have K : Poly r (fun x => (J x).n) :=
    ((size RoundInputCodeInput.roomFor RoundInputCodeInput.parameter).restrict J).raise scale
  have E : Poly r (fun x => entries (J x).h) :=
    ((size RoundInputCodeInput.roomFor (SimulatorCoinsCompute.compute_entries
      RoundInputCodeInput.roomFor RoundInputCodeInput.vertices)).restrict J).raise scale
  have S := (HonestImplementationEndpoint.machine hf C W).scale.rounds
  have B : Poly r (fun x => budget A (J x)) := scale.fuel (SenderMachine.observer A)
  have L : Poly r (fun x => (P).rounds (J x).n) := (S.restrict (fun x => (J x).n)).raise K
  have U₀ : Poly r (fun x => V (J x).n) := (v.restrict (fun x => (J x).n)).raise K
  exact (polynomial E U₀ B L).mono fun x =>
    capacity (RoundScheduleTraffic.history A (D x) (guard _) (hist x))

end
end OwfCommit.RoundScheduleSpace
