import V19FlowProofRead

/-! The measured address contains the original fair draw and the full transcript. -/
namespace OwfCommit.V19FlowProofLayout

open V19StackProofCode (Word)
open V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofJoin V19RoutineProofMul
open V19RoutineProofFlush (fits_of_computes)
open V19RoutineProofPair (pack pair pack_len)
open V19RoutineProofScan (project prefixLen wrap)
open V19RoutineProofPredicate (natLt iteWord)
open V19CircuitProofPacket (cat)
open V19UniformWordMachine (Machine)
open V19DecodeProofLoad (gatesOf)
open V19ScheduleProofPlan (bytes bytes_length)
open V19CoherentProofShape (Setup bank reads outputs input input_length clock clock_length zeroes)
open V19CoherentProofStage (Bounded ComputesPlan)
open V19FlowProofSpec (Family Specification Uniform record)
open V19FlowProofBorn (scheduled)
open scoped Classical
open V19CoherentProofShape (physical workspace bits of_bits lead lead_length traceWord trace_length atState desc_state)
open V19CoherentProofScatter (desc)
open V19CoherentProofReport (answer)
open V19PathProofLayout (W realization)
open V19PathProofSpec (finish)
open V19FlowProofRead (skip tossed trail)
open V19FiniteGateSet (basis)
open V19GateStream (rawStep)
open V19DecodeProofList (Commands)
open V19ScheduleProofPlan (Plan)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} (B : Setup) (M : Machine) (width : B.p = Nat.clog 2 d)

theorem commands : (W B M width).forward.map rawStep =
    (V19PathProofLayoutCode.forward B M).map rawStep := by
  obtain ⟨p,k,t,c,header⟩ := B
  change p = Nat.clog 2 d at width
  subst p
  rfl

theorem space : (W B M width).q = physical B M := by
  change Nat.clog 2 d + workspace B M + 2 = B.p + workspace B M + 2
  rw [width]

theorem fits : skip B + B.c + B.t * B.k ≤ (W B M width).q := by
  rw [space]
  unfold skip physical
  rw [V19CoherentProofShape.work_eq]
  unfold reads
  omega

theorem trace (dim : 2^B.p = d) (P : Bits B.c → Plan d B.k)
    (size : Bounded B P) (ok : ComputesPlan B M P)
    (x : Bits B.c) (h : List (Bits B.k)) (len : h.length = B.t) (i : Fin d) :
    let R := realization B M width dim P size ok
    let w := desc (finish (W B M width) (R.labels x h) i)
    tossed B w = x ∧ trail B w = h := by
  let y := (P x).accept h
  have eq : desc (finish (W B M width) ((realization B M width dim P size ok).labels x h) i) =
      lead B dim i ++ traceWord B M y x B.t h (answer B y) := by
    obtain ⟨p,k,t,c,header⟩ := B
    change p = Nat.clog 2 d at width
    subst p
    exact desc_state _ M dim y x le_rfl len.le _ i
  let pre := lead B dim i ++ [y] ++ B.header ++ clock B B.t
  let rest := zeroes ((B.t-h.length)*B.k) ++ zeroes (V19CoherentProofShape.work B M) ++
    List.ofFn (answer B y) ++ [false,false]
  have len0 : pre.length = skip B := by
    simp only [pre,List.length_append,lead_length,List.length_singleton,clock_length B le_rfl,skip]
  have cut := V19FlowProofRead.split B x h len pre rest len0
  dsimp only
  rw [eq]
  simpa only [pre,rest,traceWord,input,List.append_assoc,List.cons_append,
    List.nil_append] using cut

end

end OwfCommit.V19FlowProofLayout
