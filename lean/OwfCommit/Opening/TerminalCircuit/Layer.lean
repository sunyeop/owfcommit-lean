import OwfCommit.Opening.TerminalCircuit.Columns
import OwfCommit.Opening.TerminalCircuit.Family
import OwfCommit.Circuits.Wiring.LayoutEmit

/-! Uniform generation of the initialized schedule and the final readout
step on the two rotated ancillary wires. -/
namespace OwfCommit.TerminalCircuitLayer

open ClassicalInteraction
open StackProgramCode (Word)
open StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin WordAlgorithmMul
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmPair (pack pair pack_len)
open WordAlgorithmScan (project prefixLen wrap)
open WordAlgorithmPredicate (natLt iteWord)
open GateArithmeticPacket (cat)
open UniformWordMachine (Machine)
open VerifierInputList (Commands)
open HonestImplementationBits (len)
open GateStream (rawStep)
open VerifierInputWalk (Steps)
open RoundSchedulePlan (Plan pad pad_read bytes bytes_length)
open CoherentSimulationShape (Setup physical bits of_bits zeroes)
open ProverInitializationScript (History)
open ProverInitializationTape (Tape)
open GateArithmeticTable (room lift source extended)
open WordAlgorithmSlice (take drop)
open WordAlgorithmTable (Given table)
open WordAlgorithmLoop (Range)
open WordAlgorithmSum (numEq)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 2300

open TerminalCircuitTicket (Ticket key scale Fields)
open TerminalCircuitPlan (Job Short Covers plan prep read arm short)
open TerminalCircuitLocal (Test)
open TerminalCircuitEmit (Writes)
open ProverInitializationPanel (Shape Sized)
open CoherentSimulationStage (ComputesPlan)
open GateStream (encodeStep)
open WordAlgorithmSequence (serial count)
open VerifierInputLoad (gatesOf instructions)
open WordAlgorithmPredicate (natEq)
open WordAlgorithmRelease (literal)
open TerminalCircuitArm (Coord desc)

open TerminalCircuitPlan (setup)
open TerminalCircuitColumns (forward stageAt rest)
open TerminalCircuitRotate (init tick)
open CircuitWiringLayoutSizes (Sizes)
open CircuitWiringLayoutEmit (stage_commands)
open CoherentSimulationLayout (stage)
open CoherentSimulationShape (workspace)
open WordAlgorithmList (concatenate)

variable {X : Type} {r : X → ℕ} {u : X → Word} (B : X → Setup)
    (M : Machine) (S : Sizes r u B)

include S in
theorem start (H : Computes r u (fun x => (B x).header)) :
    Commands r u (fun x => (init (B x) M).map rawStep) :=
  TerminalCircuitRotate.emit (fun i => SimulatorCoinsInitShape.prepare (B i) M) S.input
    (plus S.input S.p (S.workspaceDigits M)) (SimulatorCoinsInitShape.commands M (S := B)
      S.input (S.physicalDigits M) S.p S.t H S.c)

include S in
theorem step (j : ∀ x, Fin (B x).t) (J : Computes r u (digits fun x => (j x).val)) :
    Commands r u (fun x => (tick (B x) M (j x)).map rawStep) :=
  TerminalCircuitRotate.emit (fun x => stage (B x) M (j x)) S.input
    (plus S.input S.p (S.workspaceDigits M)) (stage_commands S M j J)

include S in
theorem all {n : X → ℕ} (N : Computes r u (digits n))
    (j : ∀ x, Fin (n x) → Fin (B x).t)
    (J : ∀ x i, (j x i).val = i.val) :
    Commands r u (fun x => ((List.finRange (n x)).flatMap
      (fun i => tick (B x) M (j x i))).map rawStep) := by
  let indexed : Sizes (source n r) (extended n u) (fun i => B i.1) :=
    ⟨room S.input N,lift S.input N S.p,lift S.input N S.k,lift S.input N S.t,
      lift S.input N S.c,lift S.input N S.header⟩
  have Y := step _ M indexed (fun i => j i.1 i.2)
    (numEq (GateArithmeticTable.index S.input N) (fun i => (J i.1 i.2).symm))
  simp only [List.map_flatMap]
  exact GateStreamCodeCommands.flat S.input N (f :=
    fun x i => (tick (B x) M (j x i)).map rawStep) Y

variable {p a k t : X → ℕ} {header : X → Word}
local notation "family" => fun x => setup (p x) (a x) (k x) (t x) (header x)

theorem words (F : Sizes r u family) (T : Computes r u (digits t))
    (H : Computes r u header) :
    Commands r u (fun i => (forward (p := p i) (a := a i) (k := k i) (t := t i)
      (header i) M).map rawStep) ∧
    Commands r u (fun i => (tick ((family) i) M ⟨t i+1,by change _ < t i+2; omega⟩).map rawStep) := by
  have N := plus F.input T (number F.input 1)
  refine ⟨?_,step _ M F (fun i => ⟨t i+1,by change _ < t i+2; omega⟩) N⟩
  simp only [forward,rest,List.drop_zero,List.map_append]
  exact concatenate F.input (start _ M F H)
    (all _ M F N (fun _ j => j.castSucc) (fun _ _ => rfl))

end
end OwfCommit.TerminalCircuitLayer
