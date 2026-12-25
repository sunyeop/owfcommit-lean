import V19CoherentProofInput

/-! Parse a clocked transcript, ignoring the newly written slot on the cleanup pass. -/
namespace OwfCommit.V19CoherentProofFields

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
open V19CoherentProofInput
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {A : Program} {Q : BitProtocol} (z : View A Q)

def suffix := List.ofFn z.x ++ bytes (z.hist ++ z.extra) ++ pad z

theorem split :
    after A Q z = clock (B z) z.hist.length ++ suffix z := by
  simp only [after,suffix,List.append_assoc]

theorem tick :
    clock (B z) z.hist.length ++ suffix z =
      pack z.hist.length (zeroes ((B z).t-z.hist.length) ++ suffix z) := by
  have e : (B z).t + 1 - z.hist.length = ((B z).t-z.hist.length)+1 := by
    have := valid z
    omega
  simp only [clock,e,pack,ones,zeroes,List.replicate_succ,List.append_assoc,List.cons_append]

theorem tail (T : Computes (@r A Q) u (digits fun w => (B w).t)) :
    Computes (@r A Q) u (digits fun w => w.hist.length) ∧
    Computes (@r A Q) u suffix := by
  have F := fits A Q
  have S := (field A Q).2
  constructor
  · apply (prefixLen F S).output
    intro w
    simp only [digits,split,tick,V19RoutineProofFrame.leading_pack]
  · apply (V19RoutineProofSlice.drop F S (plus F T (number F 1))).output
    intro w
    rw [split,← clock_length _ (valid w),List.drop_left]

def remaining := bytes (z.hist ++ z.extra) ++ pad z

theorem suffix_eq : suffix z = List.ofFn z.x ++ remaining z := List.append_assoc ..

theorem rest_eq : remaining z = bytes z.hist ++ (bytes z.extra ++ pad z) := by
  simp only [remaining,bytes,List.flatMap_append,List.append_assoc]

theorem contents
    (T : Computes (@r A Q) u (digits fun w => (B w).t))
    (C : Computes (@r A Q) u (digits fun w => (B w).c))
    (K : Computes (@r A Q) u (digits fun w => (B w).k)) :
    Computes (@r A Q) u (fun w => List.ofFn w.x) ∧
    Computes (@r A Q) u (fun w => bytes w.hist) ∧
    Computes (@r A Q) u (digits fun w => w.hist.length) := by
  have F := fits A Q
  obtain ⟨L,S⟩ := tail T
  have len : ∀ w : View A Q, (List.ofFn w.x).length = (B w).c := fun w => List.length_ofFn
  refine ⟨?_,?_,L⟩
  · apply (V19RoutineProofSlice.take F S C).output
    intro w
    rw [suffix_eq,← len,List.take_left]
  · have D : Computes (@r A Q) u remaining := by
      apply (V19RoutineProofSlice.drop F S C).output
      intro w
      rw [suffix_eq,← len,List.drop_left]
    apply (V19RoutineProofSlice.take F D (times F L K)).output
    intro w
    have e : (bytes w.hist).length = w.hist.length * (B w).k := bytes_length w.hist
    rw [rest_eq,← e,List.take_left]

end

end OwfCommit.V19CoherentProofFields
