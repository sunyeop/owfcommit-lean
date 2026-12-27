import OwfCommit.Circuits.Turing.TMReverseSimulation
import OwfCommit.Circuits.Turing.TMReverseDecode
import OwfCommit.Circuits.Participants.Prefix
import OwfCommit.Circuits.AdaptiveControl.AdaptiveCompilerScopeInput
import OwfCommit.Machines.WordAlgorithms.Total

/-!
# Computing the timeout from a public size

A controller with the public unary size and an unrestricted query can
compute its own polynomial budget. Only the header and a bounded prefix
are copied. The total interpreter counts the simulated instructions, so
a timeout can be distinguished from an empty successful output. The
translator to TM then removes the external clock of that interpreter.
-/
namespace OwfCommit.CircuitTMReverse

open UniformWordMachine (Machine Result)
open StackProgramCompose (Outputs)
open StackProgramUnary (ones)
open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin (digits number plus)
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmPair (pack pair)
open WordAlgorithmTotal (report)
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

theorem payload_report (v : Option Result) : payload (report v) = v.map Result.output := by
  cases v with
  | none => rfl
  | some r => exact payload_packet r.steps r.output

theorem pack_drop (n k : ℕ) (w : Word) :
    ((pack n w).take (n+1+k)).drop (n+1) = w.take k := by
  rw [List.drop_take,Nat.add_sub_cancel_left,pack,List.drop_append]
  simp [ones]

variable (M : Machine)

/-- The public header and at most the number of query cells accessible
to the original stack program. -/
def width (n : ℕ) : ℕ := n+1+M.fuel n

private theorem width_computes : Computes id (digits id) (digits (width M)) := by
  have fit : Fits (id : ℕ → ℕ) (digits id) := WordAlgorithmJoin.fit.mpr (self _)
  exact plus fit (plus fit (identity _ _) (number fit 1))
    (WordAlgorithmMul.fuel fit (identity _ _) M.coefficient M.degree)

private theorem short_interpreter :
    ∃ A : Machine, ∀ n (z : Word), z.length ≤ width M n →
      Outputs A n (pack n z) (report (M.run n (z.drop (n+1)))) := by
  let X := {p : ℕ × Word // p.2.length ≤ width M p.1}
  let r : X → ℕ := fun x => x.1.1
  let word : X → Word := fun x => x.1.2
  have bound : Fits r word :=
    (((self r).add (const r 1)).add ((self r).fuel M)).mono fun x => x.2
  have input : Fits r (pair r word) := WordAlgorithmPair.bounded (self r) bound
  have size := WordAlgorithmPair.head input
  have query := WordAlgorithmSlice.drop input (WordAlgorithmPair.tail input)
    (plus input size (number input 1))
  have emit := (WordAlgorithmTotal.machine input M query size).1
  obtain ⟨A,ok⟩ := WordAlgorithmRelease.machine emit (fits_of_computes emit input)
  exact ⟨A,fun n z hz => ok ⟨(n,z),hz⟩⟩

/-- No restriction on the length of the query after the delimiter. -/
theorem reporting_machine :
    ∃ A : Machine, ∀ n (w : Word), Outputs A n (pack n w) (report (M.run n w)) := by
  obtain ⟨A,ok⟩ := CircuitPrefix.compile_generated 0 (width_computes M)
    (fun n z => report (M.run n (z.drop (n+1)))) (short_interpreter M)
  refine ⟨A,fun n w => ?_⟩
  have h := ok n [] w rfl
  simp only [List.nil_append,width,pack_drop] at h
  rwa [AdaptiveCompilerScope.Input.run_take M n (w.take (M.fuel n)) w (by simp)] at h

/-- A unary generator can emit the exact report even when the simulated
machine times out. Its tape contains no delimiter or auxiliary budget. -/
theorem unary_report : Uniform (fun n => report (M.run n (ones n))) := by
  have fit : Fits (id : ℕ → ℕ) (digits id) := WordAlgorithmJoin.fit.mpr (self _)
  have emit := (WordAlgorithmTotal.machine fit M (identity _ _) (identity _ _)).1
  obtain ⟨A,ok⟩ := WordAlgorithmRelease.machine emit (fits_of_computes emit fit)
  exact unary_generator (M := A) ok

/-- A fixed, unclocked TM on the public size followed by the query.
The output encodes the original step count as well as the bit string.
The time polynomial depends on the public size alone. -/
theorem public_report :
    ∃ (T Q : Type) (A : TM T Q) (c k : ℕ), ∀ n (w : Word),
      ∃ cost : ℕ, cost ≤ c*(n+1)^k ∧
        A.halts (A.single (pack n w)) ⟨some (report (M.run n w)),cost⟩ := by
  obtain ⟨B,ok⟩ := reporting_machine M
  refine ⟨_,_,compile B.program,2*B.coefficient,B.degree,fun n w => ?_⟩
  rw [Nat.mul_assoc]
  exact total (ok n w)

/-- Actual rejection on timeout and exact output on success, including
the empty word. The query length is unrestricted. Only the public size
is supplied, as a unary prefix. No budget is supplied on any tape. -/
theorem public_machine :
    ∃ (T Q : Type) (A : TM T Q) (c k : ℕ), ∀ n (w : Word),
      ∃ cost : ℕ, cost ≤ c*(n+1)^k ∧
        A.halts (A.single (pack n w)) ⟨(M.run n w).map Result.output,cost⟩ := by
  obtain ⟨T,Q,A,c,k,ok⟩ := public_report M
  refine ⟨T,_,decoded A,c,k,fun n w => ?_⟩
  obtain ⟨cost,bound,run⟩ := ok n w
  exact ⟨cost,bound,by rw [← payload_report]; exact decoded_single A run⟩

theorem unary_machine :
    ∃ (T Q : Type) (A : TM T Q) (c k : ℕ), ∀ n,
      ∃ cost : ℕ, cost ≤ c*(n+1)^k ∧
        A.halts (A.single (ones n)) ⟨(M.run n (ones n)).map Result.output,cost⟩ := by
  obtain ⟨T,Q,A,c,k,ok⟩ := unary_report M
  refine ⟨T,_,decoded A,c,k,fun n => ?_⟩
  obtain ⟨cost,bound,run⟩ := ok n
  exact ⟨cost,bound,by rw [← payload_report]; exact decoded_single A run⟩

end OwfCommit.CircuitTMReverse
