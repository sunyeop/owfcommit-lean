import V19LastProofColumns
import V19LastProofFamily
import V19WireProofLayoutEmit

/-! Uniform generation of the initialized schedule and the final readout
step on the two rotated ancillary wires. -/
namespace OwfCommit.V19LastProofLayer

open ClassicalInteraction
open V19StackProofCode (Word)
open V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofJoin V19RoutineProofMul
open V19RoutineProofFlush (fits_of_computes)
open V19RoutineProofPair (pack pair pack_len)
open V19RoutineProofScan (project prefixLen wrap)
open V19RoutineProofPredicate (natLt iteWord)
open V19CircuitProofPacket (cat)
open V19UniformWordMachine (Machine)
open V19DecodeProofList (Commands)
open V19HonestProofBits (len)
open V19GateStream (rawStep)
open V19DecodeProofWalk (Steps)
open V19ScheduleProofPlan (Plan pad pad_read bytes bytes_length)
open V19CoherentProofShape (Setup physical bits of_bits zeroes)
open V19BootProofScript (History)
open V19BootProofTape (Tape)
open V19CircuitProofTable (room lift source extended)
open V19RoutineProofSlice (take drop)
open V19RoutineProofTable (Given table)
open V19RoutineProofLoop (Range)
open V19RoutineProofSum (numEq)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 2300

open V19LastProofTicket (Ticket key scale Fields)
open V19LastProofPlan (Job Short Covers plan prep read arm short)
open V19LastProofLocal (Test)
open V19LastProofEmit (Writes)
open V19BootProofPanel (Shape Sized)
open V19CoherentProofStage (ComputesPlan)
open V19GateStream (encodeStep)
open V19RoutineProofSequence (serial count)
open V19DecodeProofLoad (gatesOf instructions)
open V19RoutineProofPredicate (natEq)
open V19RoutineProofRelease (literal)
open V19LastProofArm (Coord desc)

open V19LastProofPlan (setup)
open V19LastProofColumns (forward stageAt rest)
open V19LastProofRotate (init tick)
open V19WireProofLayoutSizes (Sizes)
open V19WireProofLayoutEmit (stage_commands)
open V19CoherentProofLayout (stage)
open V19CoherentProofShape (workspace)
open V19RoutineProofList (concatenate)

variable {X : Type} {r : X → ℕ} {u : X → Word} (B : X → Setup)
    (M : Machine) (S : Sizes r u B)

include S in
theorem start (H : Computes r u (fun x => (B x).header)) :
    Commands r u (fun x => (init (B x) M).map rawStep) :=
  V19LastProofRotate.emit (fun i => V19DrawProofInitShape.prepare (B i) M) S.input
    (plus S.input S.p (S.workspaceDigits M)) (V19DrawProofInitShape.commands M (S := B)
      S.input (S.physicalDigits M) S.p S.t H S.c)

include S in
theorem step (j : ∀ x, Fin (B x).t) (J : Computes r u (digits fun x => (j x).val)) :
    Commands r u (fun x => (tick (B x) M (j x)).map rawStep) :=
  V19LastProofRotate.emit (fun x => stage (B x) M (j x)) S.input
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
    (numEq (V19CircuitProofTable.index S.input N) (fun i => (J i.1 i.2).symm))
  simp only [List.map_flatMap]
  exact V19SelectProofCommands.flat S.input N (f :=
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
end OwfCommit.V19LastProofLayer
