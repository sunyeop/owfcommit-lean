import V19BridgeProofRail
import V19BootProofRow
import V19OpeningTerminalDecode
import V19DecodeProofReport

/-! Generate both adaptive answers, their common rotation and the local response reports. -/
namespace OwfCommit.V19BridgeProofMotor

open ClassicalInteraction
open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofFlush V19RoutineProofGrowth V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofPacket (cat)
open V19UniformWordMachine (Machine Result)
open V19HonestProofBits (len)
open V19RoutineProofSum (numEq)
open V19NPRowCodec (encodeNat encodeTranscript)
open V19RoundProofBinary (encoded number_of_repr)
open V19RoutineProofScan (wrap project scan)
open GraphWire (frame encodeVector)
open V19CircuitProofTable (room lift)
open V19RoutineProofSequence (serial Data)
open V19RoutineProofTrace (record)
open V19FiniteGateSet
open V19GateStream (rawStep encodeStep)
open V19DecodeProofWalk (Steps)
open V19DecodeProofList (Commands)
open V19RoutineProofList (concatenate)
open V19OpeningNativeControl (enableWire scratchWire dataWire)
open V19RoutineProofPredicate (Checks natEq natLt iteWord branch transfer)
open V19RoutineProofEqual (words)
open V19HonestProofBits (both neg)
open V19HonestProofCases (Bit)
open V19LastProofArm (Coord desc)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

open ArgumentReduction GraphInteraction HamiltonianProtocol ProverInstruments
open V19SharedOpeningProgram (Hardware Query Program adaptive adaptivePhysical guarded)
open V19OpeningCommonLayoutCore (adaptiveAnswers adaptiveFit adaptiveEnv rotationWord)
open V19OpeningCommonLayout (width)
open V19BootProofRow (Public)
open V19GuardProofBasic (Traces)
open V19DecodeProofLoad (instructions)
open V19DecodeProofReport (save)

variable {X : Type} {r n p j m : X → ℕ} {u x c : X → Word} {G : X → GraphInstance}
    {t : ∀ i, Commitments (G i).vertices} {R : Relation} (A : Program R)

local notation "response[" i "]" => adaptiveAnswers A (n i) (p i) (x i) (G i) (j i) (t i) (c i)
local notation "fit[" i "]" => adaptiveFit A (n i) (p i) (x i) (G i) (j i) (t i) (c i)
local notation "size[" i "]" => adaptiveEnv A (n i) (p i) (x i) (G i) (j i) (t i) (c i)
local notation "wires[" i "]" => width (p i) (size[i])
local notation "go[" i "]" => V19OpeningCommonLayout.word (response[i]) (fit[i])
local notation "changeBasis[" i "]" => rotationWord A (n i) (p i) (x i) (G i) (j i) (t i) (c i)
local notation "dataAt[" i "]" => V19OpeningTerminalDecode.word A (n i) (p i) (x i) (G i) (j i) (t i) (c i)
local notation "layoutAt[" i "]" => V19OpeningTerminalDecode.layout A (n i) (p i) (x i) (G i) (j i) (t i) (c i) (m i)

structure Ready (r : X → ℕ) (u : X → Word) (n p : X → ℕ) (x : X → Word)
    (G : X → GraphInstance) (j : X → ℕ) (t : ∀ i, Commitments (G i).vertices) (c : X → Word) : Prop where
  input : Fits r u
  row : Public r u n x G j
  width : Computes r u (digits p)
  history : Traces r u t
  control : Computes r u c

theorem Ready.pull {Y : Type} {v : Y → Word} (a : Ready r u n p x G j t c) (σ : Y → X)
    (input : Fits (r ∘ σ) v) (U : Computes (r ∘ σ) v (u ∘ σ)) :
    Ready (r ∘ σ) v (n ∘ σ) (p ∘ σ) (x ∘ σ) (G ∘ σ) (j ∘ σ)
      (fun i => t (σ i)) (c ∘ σ) :=
  ⟨input,(a.row.restrict σ).rebase U,U.seq (a.width.restrict σ),U.seq (a.history.restrict σ),
    U.seq (a.control.restrict σ)⟩

local notation "request[" i "," b "]" => Query.answer (n i) ⟨x i,G i,j i,t i,c i,2^p i⟩ b
local notation "effect[" i "," b "]" => adaptivePhysical A.toHardware (n i) (2^p i) (request[i,b])

theorem describe (a : Ready r u n p x G j t c) (b : Bool) :
    Computes r u (digits fun i => (response[i] b).env) ∧
    Computes r u (fun i => (effect[i,b]).2) ∧
    Commands r u (fun i => instructions (response[i] b)) := by
  have D := numEq a.width (g := fun i => Nat.clog 2 (2^p i))
    (fun _ => (Nat.clog_pow _ _ Nat.one_lt_two).symm)
  have Q := V19BootProofRow.answer (t := t) (b := fun _ => b)
    a.input a.row a.width a.history a.control (literal a.input [b])
  have W := V19DecodeProofLoad.describe A.toHardware a.input Q a.row.time (d := fun i => 2^p i)
    (fun _ => by rw [Nat.clog_pow _ _ Nat.one_lt_two]) D
  refine ⟨W.space.output ?_,(byBit a.input W.ready
    (cat a.input (literal a.input [true]) Q) (literal a.input [false])).output ?_,W.steps.output ?_⟩
  all_goals
    intro i
    simp only [digits,adaptiveAnswers,adaptivePhysical]
    cases adaptive A.toHardware (n i) (2^p i) (request[i,b]).encode <;> rfl

theorem env (a : Ready r u n p x G j t c) : Computes r u (digits fun i => size[i]) :=
  maximum a.input (describe A a false).1 (describe A a true).1

theorem width_code (a : Ready r u n p x G j t c) : Computes r u (digits fun i => wires[i]) :=
  plus a.input (plus a.input (plus a.input a.width (number a.input 1)) (env A a)) (number a.input 2)

theorem run (a : Ready r u n p x G j t c) (b : Bool) :
    Commands r u (fun i => (go[i] b).map rawStep) :=
  V19BridgeProofLayout.commands (fun i => response[i]) (fun i => fit[i]) b a.input
    a.width (env A a) (describe A a b).1 (describe A a b).2.2

theorem rotation (a : Ready r u n p x G j t c) :
    Commands r u (fun i => (changeBasis[i]).map rawStep) := by
  have V := V19BridgeProofRail.reverse (w := fun i => go[i] false) a.input (run A a false)
  apply (concatenate a.input V (run A a true)).output
  intro i
  simp only [rotationWord,List.map_append]
  rfl

theorem report (a : Ready r u n p x G j t c) (b : Bool)
    {k : ∀ i, Coord (response[i] b).env} (B : Computes r u (fun i => desc (k i))) :
    Computes r u (fun i => V19OpeningTerminalDecode.report A (n i) (p i) (x i) (G i) (j i)
      (t i) (c i) b (k i)) := by
  have W := V19DecodeProofReport.label (i := k) a.input (guarded A.observer)
    (describe A a b).2.1 a.row.time B
  apply (V19RoutineProofScan.read a.input W).1.output
  intro i
  unfold V19OpeningTerminalDecode.report
  cases V19SharedOpening.report (guarded A.observer) (n i) (effect[i,b]).2 (k i) with
  | none => rfl
  | some mc =>
    rcases mc with ⟨m,c⟩
    exact V19RoutineProofScan.left ..

end
end OwfCommit.V19BridgeProofMotor
