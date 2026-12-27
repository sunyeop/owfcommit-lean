import OwfCommit.Circuits.MeasuredPrograms.Input

/-! A single classical gate selector for every input, including the erase pass of each intermediate step. -/
namespace OwfCommit.MeasuredProgramMachine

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
open MeasuredProgramInput
open CoherentSimulationAligned (request)
open CoherentSimulationReport (answer)
open CoherentSimulationMachine (emitRequest emitAnswer)
open WordAlgorithmRelease (literal)
open MeasuredProgramPaths (silent)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {A : Config X} {v : X → ℕ} (P : Family A.p A.k A.c v)

def response (P : Family A.p A.k A.c v) (z : View A) : Word :=
  if z.hist.length < (B z).t then
    List.ofFn (request (B z) (gatesOf ((P z.J z.x).word z.hist)))
  else List.ofFn (answer (B z) false)

theorem ready (M : Machine) (ok : ∀ z : View A, Outputs M (r z) (u z) (response P z))
    (a : X) : ComputesPlan (setup A a) M (scheduled (P a)) := by
  constructor
  · intro x h lt
    let z : View A := ⟨a,x,h,[],by rw [List.append_nil]; exact lt.le⟩
    have eq := ok z
    rw [response,ite_eq_left (show z.hist.length < (B z).t from lt)] at eq
    simp only [u,tape,z,List.append_nil] at eq
    exact eq
  · intro x h lt y
    let z : View A := ⟨a,x,h,[y],by rw [List.length_append,List.length_singleton]; exact lt⟩
    have eq := ok z
    rw [response,ite_eq_left (show z.hist.length < (B z).t from lt)] at eq
    exact eq
  · intro x h endTime
    let z : View A := ⟨a,x,h,[],by rw [List.append_nil]; exact endTime.le⟩
    have eq := ok z
    rw [response,ite_eq_right (show ¬ z.hist.length < (B z).t from Nat.not_lt.mpr endTime.ge)] at eq
    simp only [u,tape,z,List.append_nil,endTime] at eq
    exact eq

variable (S : Specification A.size A.arg A.t P)

include S in
theorem compute : Computes (@r _ A) u (response (A := A) P) := by
  have inp := fits A
  have bound := scale A
  have R := (field A).1
  let j := fun z : View A => z.J
  have L := R.compose (f := j) S.memory bound
  have K := R.compose (f := j) S.width bound
  have T := R.compose (f := j) S.count bound
  have N := R.compose (f := j) S.random bound
  obtain ⟨V,D,E⟩ := contents (A := A) T N K
  have cmd := (S.uniform j View.x View.hist inp (R.compose (f := j) S.scale bound)
    R V D E valid).1
  exact iteWord inp (natLt inp E T) (emitRequest B inp L K cmd)
    (emitAnswer B inp L K (a := fun _ => false) (literal inp [false]))

include S in
theorem uniform :
    ∃ M : Machine, ∀ a, ComputesPlan (setup A a) M (scheduled (P a)) := by
  obtain ⟨M,ok⟩ := GateArithmeticEmit.release (fits A) (compute (A := A) P S)
  exact ⟨M,ready P M ok⟩

include S in
theorem bounded (a : X) : Bounded (setup A a) (scheduled (P a)) :=
  ⟨fun b => S.bounds a b⟩

end

end OwfCommit.MeasuredProgramMachine
