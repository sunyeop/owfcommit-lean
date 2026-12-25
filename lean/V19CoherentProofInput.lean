import V19CoherentProofStage
import V19ScheduleProofEndpoint
import V19DrawProofRound

/-! Recover the public instance and bound the size of every scheduled gate request. -/
namespace OwfCommit.V19CoherentProofInput

open V19StackProofCode (Word)
open V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofJoin V19RoutineProofMul
open V19RoutineProofFlush (fits_of_computes)
open V19RoutineProofPair (pack pair pack_len)
open V19RoutineProofScan (project prefixLen wrap)
open V19RoutineProofPredicate (natLt iteWord)
open V19CircuitProofPacket (cat)
open V19AdaptiveVerifierProgram (Program)
open V19UniformWordMachine (Machine)
open V19DecodeProofLoad (gatesOf)
open V19ScheduleProofPlan (bytes bytes_length)
open V19ScheduleProofControl (slot steps)
open V19ScheduleProofSchedule (schedule)
open V19CoherentProofShape (Setup bank reads outputs input input_length clock clock_length zeroes)
open V19CoherentProofStage (Bounded ComputesPlan)
open GuessCircuitCost (Round)
open V19PublicKey (Index)
open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)
open V19RoundProofInput (roomFor)
open V19DrawProofBits (width)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

set_option maxRecDepth 2400
attribute [local irreducible] V19Grid.schedule

variable (A : Program) (Q : BitProtocol) (J : Round)

def header (J : Round) := pack J.size (GraphWire.frame (V19RoundInput.input J))

def setup : Setup := ⟨Nat.clog 2 J.d,slot A J,steps Q J,width Q J.n J.h,header J⟩

theorem headerCode : V19RoundProofInput.Run header :=
  V19RoutineProofPair.mk roomFor V19RoundProofInput.rank (wrap roomFor (identity _ _))

theorem bounded : Bounded (setup A Q J) (schedule A Q J) := by
  constructor
  intro x h _ W eq
  obtain ⟨H,ph,ready⟩ := V19ScheduleProofSchedule.source A Q J x h eq
  let q := V19AdaptiveVerifierProgram.request J H ph
  have size := V19AdaptiveVerifierProgram.load_size (V19InputSizedVerifier.reclock A J.size) q ready
  rw [V19InputSizedVerifier.gate_fuel] at size
  refine ⟨V19AdaptiveVerifierBranch.loaded_blank (V19InputSizedVerifier.reclock A J.size) q ready,?_,?_⟩
  · exact (Nat.le_add_right _ _).trans size
  · exact (Nat.le_add_left _ _).trans size

/-- During erasure the next measured string is already present. The decoder
uses the counter rather than the payload to find the end of the old prefix. -/
structure View (A : Program) (Q : BitProtocol) where
  J : Round
  x : Bits (width Q J.n J.h)
  hist : List (Bits (slot A J))
  extra : List (Bits (slot A J))
  bound : (hist ++ extra).length ≤ steps Q J

variable {A Q} (z : View A Q)

abbrev B := setup A Q z.J

abbrev r := reads (B z)

def pad := zeroes (((B z).t - (z.hist ++ z.extra).length) * (B z).k)

def tape := input (B z) z.x z.hist.length (z.hist ++ z.extra)

def u := V19GateStream.unary (r z) ++ tape z

theorem valid : z.hist.length ≤ (B z).t := by
  have h := z.bound
  rw [List.length_append] at h
  exact (Nat.le_add_right _ _).trans h

theorem tape_size : (tape z).length = r z := input_length (B z) (valid z) z.x z.bound

theorem wrap_tape : u z = pack (r z) (tape z) := V19DecodeProofField.unary_append ..

variable (A Q)

theorem fits : Fits (@r A Q) u := by
  apply ((self _).add ((self _).add (const _ 1))).mono
  intro z
  rw [wrap_tape,pack_len,tape_size]

theorem scale : Poly (@r A Q) (fun z => z.J.size) := by
  apply (self _).mono
  intro z
  change z.J.size ≤ (header z.J).length + _ + _ + _
  rw [header,pack_len]
  omega

def after (w : View A Q) : Word :=
  clock (B w) w.hist.length ++ List.ofFn w.x ++ bytes (w.hist ++ w.extra) ++ pad w

theorem field :
    Computes (@r A Q) u (fun w => V19RoundInput.input w.J) ∧
    Computes (@r A Q) u (after A Q) := by
  have a : Computes (@r A Q) u (pair r tape) := (identity _ _).output wrap_tape
  have b := a.seq (V19RoutineProofPair.tail (fits_of_computes a (fits A Q)))
  have c : Computes (@r A Q) u (pair (fun w => w.J.size)
      (fun w => GraphWire.frame (V19RoundInput.input w.J) ++ after A Q w)) := by
    apply b.output
    intro w
    simp only [tape,input,after,pad,B,setup,header,pair,pack,List.append_assoc,List.cons_append]
  exact project (fits A Q) (c.seq (V19RoutineProofPair.tail (fits_of_computes c (fits A Q))))

end

end OwfCommit.V19CoherentProofInput
