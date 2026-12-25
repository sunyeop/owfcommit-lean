import V19FlowProofRead

/-! Fixed-width extraction is polynomial on every possible physical bit string. -/
namespace OwfCommit.V19FlowProofParse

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
open V19CoherentProofShape (bits of_bits)
open V19FlowProofRead (remaining tossed trail skip bytes_chunks chunks_len)
open V19RoutineProofSlice (take drop)
open V19HonestProofBits (len)
open V19WireProofLayoutSizes (Sizes)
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

end OwfCommit.V19FlowProofParse
