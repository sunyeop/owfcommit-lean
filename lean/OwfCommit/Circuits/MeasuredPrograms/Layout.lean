import OwfCommit.Circuits.MeasuredPrograms.Read

/-! The measured address contains the original fair draw and the full transcript. -/
namespace OwfCommit.MeasuredProgramLayout

open StackProgramCode (Word)
open StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin WordAlgorithmMul
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmPair (pack pair pack_len)
open WordAlgorithmScan (project prefixLen wrap)
open WordAlgorithmPredicate (natLt iteWord)
open GateArithmeticPacket (cat)
open UniformWordMachine (Machine)
open VerifierInputLoad (gatesOf)
open RoundSchedulePlan (bytes bytes_length)
open CoherentSimulationShape (Setup bank reads outputs input input_length clock clock_length zeroes)
open CoherentSimulationStage (Bounded ComputesPlan)
open MeasuredProgramSpec (Family Specification Uniform record)
open MeasuredProgramBorn (scheduled)
open scoped Classical
open CoherentSimulationShape (physical workspace bits of_bits lead lead_length traceWord trace_length atState desc_state)
open CoherentSimulationScatter (desc)
open CoherentSimulationReport (answer)
open SimulationBranchLayout (W realization)
open SimulationBranchSpec (finish)
open MeasuredProgramRead (skip tossed trail)
open FiniteGateSet (basis)
open GateStream (rawStep)
open VerifierInputList (Commands)
open RoundSchedulePlan (Plan)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} (B : Setup) (M : Machine) (width : B.p = Nat.clog 2 d)

theorem commands : (W B M width).forward.map rawStep =
    (SimulationBranchLayoutCode.forward B M).map rawStep := by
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
  rw [CoherentSimulationShape.work_eq]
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
  let rest := zeroes ((B.t-h.length)*B.k) ++ zeroes (CoherentSimulationShape.work B M) ++
    List.ofFn (answer B y) ++ [false,false]
  have len0 : pre.length = skip B := by
    simp only [pre,List.length_append,lead_length,List.length_singleton,clock_length B le_rfl,skip]
  have cut := MeasuredProgramRead.split B x h len pre rest len0
  dsimp only
  rw [eq]
  simpa only [pre,rest,traceWord,input,List.append_assoc,List.cons_append,
    List.nil_append] using cut

end

end OwfCommit.MeasuredProgramLayout
