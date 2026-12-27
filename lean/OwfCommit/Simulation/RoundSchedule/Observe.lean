import OwfCommit.Simulation.RoundSchedule.Schedule
import OwfCommit.Simulation.QueryCompiler.Wire
import OwfCommit.Simulation.Randomness.Round
import OwfCommit.Protocol.HonestImplementation.Endpoint

/-! The measured observer reads just the live prefix of each environment slot.
An idle instruction or a rejected gate word has no report. The challenge
requires exactly one bit in the first field of the report. -/
namespace OwfCommit.RoundScheduleObserve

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

theorem unpad {e k : ℕ} (b : Bits k) (fit : e ≤ k) :
    (List.ofFn b).take e = List.ofFn (pad e b) := by
  apply List.ext_getElem
  · simp [fit]
  · intro i hi hi'
    have h : i < k := (show i < e by simpa using hi').trans_le fit
    simp [pad,h]

variable {X : Type} {r : X → ℕ} {u : X → Word} {q : X → Query}
variable (A : Program) {b : ∀ x, Bits (slot A (q x).round)}

theorem read (input : Fits r u) (scale : Poly r (fun x => (q x).round.size))
    (R : Computes r u (fun x => RoundInput.input (q x).round))
    (T : Computes r u (fun x => (q x).encode))
    (B : Computes r u (fun x => List.ofFn (b x))) :
    Computes r u (fun x => save (RoundScheduleControl.read A (q x) (b x))) := by
  have H := VerifierInputEndpoint.controller A input scale R T
  apply defaultCase (o := fun x => loaded A (q x)) input H.ready (literal input [])
  · intro x h
    rw [RoundScheduleControl.read,h]
    rfl
  · intro Y p W h
    have U := input.restrict p
    have N : Computes (fun i => r (p i)) (fun i => u (p i)) (digits fun i => (W i).env) := by
      apply numEq (H.space.restrict p)
      intro i
      dsimp only
      rw [h i]
      rfl
    let i := fun y => basis (W y).env (pad (W y).env (b (p y)))
    have E := take U (B.restrict p) N
    apply (VerifierInputEndpoint.observer A (t := fun y => q (p y)) U
      (scale.restrict p) (R.restrict p) (T.restrict p) W i (E.output ?_)).output
    · intro y
      rw [RoundScheduleControl.read,h y]
      rfl
    · intro y
      simp only [i,Equiv.symm_apply_apply]
      exact unpad _ (loaded_fits A _ (h y))

variable {J : X → Round} {H : ∀ x, History (J x).h} {ph : X → Option Phase}
    {z : ∀ x, Bits (slot A (J x))}

theorem gates (input : Fits r u) (scale : Poly r (fun x => (J x).size))
    (R : Computes r u (fun x => RoundInput.input (J x)))
    (S : Stored r u H) (L : Found r u (fun _ => phase) ph) :
    Commands r u (fun x => gatesOf (selected (J := J x) A (H x) (ph x))) := by
  apply defaultCase input (present input L) (literal input [false])
  · intro x h
    dsimp only
    rw [h]
    rfl
  · intro Y p a h
    have U := input.restrict p
    have T := VerifierQueryWire.requestWire (J := fun y => J (p y)) (p := a)
      (hist := fun y => H (p y)) U (scale.restrict p) (R.restrict p) (S.restrict p)
      (recover (o := fun y => ph (p y)) U (L.restrict p) h)
    apply (VerifierInputEndpoint.controller A
      (t := fun y => request (J (p y)) (H (p y)) (a y)) U (scale.restrict p)
        (R.restrict p) T).steps.output
    intro y
    dsimp only
    rw [h y]
    rfl

theorem observe (input : Fits r u) (scale : Poly r (fun x => (J x).size))
    (R : Computes r u (fun x => RoundInput.input (J x)))
    (S : Stored r u H) (L : Found r u (fun _ => phase) ph)
    (B : Computes r u (fun x => List.ofFn (z x))) :
    Computes r u (fun x => save (report A (H x) (ph x) (z x))) := by
  apply defaultCase input (present input L) (literal input [])
  · intro x h
    rw [h]
    rfl
  · intro Y p a h
    have U := input.restrict p
    have T := VerifierQueryWire.requestWire (J := fun y => J (p y)) (p := a)
      (hist := fun y => H (p y)) U (scale.restrict p) (R.restrict p) (S.restrict p)
      (recover (o := fun y => ph (p y)) U (L.restrict p) h)
    apply (read A (q := fun y => request (J (p y)) (H (p y)) (a y)) (b := fun y => z (p y))
      U (scale.restrict p) (R.restrict p) T (B.restrict p)).output
    intro y
    rw [h y]
    rfl

variable {o : X → Report}

theorem valid (input : Fits r u) (O : Computes r u (fun x => save (o x))) :
    Bit r u (fun x => (o x).isSome) := by
  apply (WordAlgorithmScan.read input O).2.2.output
  intro x
  dsimp only
  rcases o x with _ | ⟨m,c⟩
  · rfl
  · simp [save]

def answer (b : Bool) := [b]

theorem challenge (input : Fits r u) (O : Computes r u (fun x => save (o x))) :
    Found r u (fun _ => answer) (fun x => challengeBit (o x)) := by
  have M := (WordAlgorithmScan.read input O).1
  have E := natEq input (len input M) (number input 1)
  apply (iteWord input E (cat input (literal input [true]) M) (literal input [])).output
  intro x
  dsimp only
  rcases o x with _ | ⟨m,c⟩
  · rfl
  · simp only [save,WordAlgorithmScan.left]
    rcases m with _ | ⟨b, _ | ⟨d,t⟩⟩ <;> rfl

end
end OwfCommit.RoundScheduleObserve
