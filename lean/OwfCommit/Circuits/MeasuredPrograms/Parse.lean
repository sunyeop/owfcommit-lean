import OwfCommit.Circuits.MeasuredPrograms.Read

/-! Fixed-width extraction is polynomial on every possible physical bit string. -/
namespace OwfCommit.MeasuredProgramParse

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
open CoherentSimulationShape (bits of_bits)
open MeasuredProgramRead (remaining tossed trail skip bytes_chunks chunks_len)
open WordAlgorithmSlice (take drop)
open HonestImplementationBits (len)
open CircuitWiringLayoutSizes (Sizes)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r : X → ℕ} {u : X → Word} {B : X → Setup}
  (S : Sizes r u B) (w : X → Word) (W : Computes r u w)
  (long : ∀ x, skip (B x) + (B x).c + (B x).t * (B x).k ≤ (w x).length)

include S in
theorem start : Computes r u (digits fun x => skip (B x)) := by
  have F := S.input
  exact plus F (plus F (plus F (plus F (number F 2) S.p) (number F 1)) S.header)
    (plus F S.t (number F 1))

include long in
theorem enough (x : X) : (B x).c + (B x).t * (B x).k ≤ (remaining (B x) (w x)).length := by
  rw [remaining,List.length_drop]
  have := long x
  omega

include S W long in
theorem coins :
    Computes r u (fun x => List.ofFn (tossed (B x) (w x))) := by
  have F := S.input
  apply (take F (drop F W (start S)) S.c).output
  intro x
  apply Eq.symm
  apply of_bits
  rw [List.length_take]
  have := enough w long x
  exact Nat.min_eq_left ((Nat.le_add_right _ _).trans this)

include S W long in
theorem records :
    Computes r u (fun x => bytes (trail (B x) (w x))) := by
  have F := S.input
  have R : Computes r u (fun x => remaining (B x) (w x)) := drop F W (start S)
  apply (take F (drop F R S.c) (times F S.t S.k)).output
  intro x
  apply Eq.symm
  apply bytes_chunks
  rw [List.length_take,List.length_drop]
  have := enough w long x
  apply Nat.min_eq_left
  omega

theorem length (x : X) : (trail (B x) (w x)).length = (B x).t := chunks_len ..

end

end OwfCommit.MeasuredProgramParse
