import V19CoherentProofAligned

/-! Implement the loaded word in the large register, leaving the old history intact and appending exactly one outcome. -/
namespace OwfCommit.V19CoherentProofAction

open ClassicalInteraction Matrix SimulatorCost V19FiniteGateSet
open V19DecodeProofWalk (Steps)
open V19DecodeProofLoad (instructions gatesOf cast_raw)
open V19CHVStartupWirePadding (pairBasis pairBasis_apply padWord run_pad_entry)
open V19ScheduleProofPlan (pad bytes Plan)
open V19StackProofCode (Word)
open ProverResponseLaw (insert)
open V19CanonicalFlagCoordinates (basis_append_val)
open V19GateStream (rawStep)
open scoped Classical
open V19CoherentProofPad (zeros memory port port_basis port_inj ports widen widened_code entry slice pad_index)
open V19CoherentProofPlace (Map Sync)
open V19CoherentProofScatter (desc)
open V19SelectProofLayer (sizeOfBank layer)
open V19SelectProofLaw (program)
open V19UniformWordMachine (Machine)
open V19ReversibleOWF (qubits capacity registers compileAtWidth)
open V19CoherentProofShape (Setup bank reads outputs work localWidth workspace physical zeroes of_zero
  zeroes_add zeroes_len clock clock_length input input_length traceWord trace_length lead lead_length
  atState desc_state local_eq work_eq bits of_bits place)
open V19WireProof (rename)
open V19CoherentProofPlace (finish)
open V19CoherentProofLayout
open V19StackProofCompose (Outputs)
open V19UniformInverter (inputWord ClassicalCode)
open V19CoherentProofReport (payload payload_list answer)
open V19CoherentProofLoad (Ready)
open V19CoherentProofColumn (recorded)
open V19CoherentProofScatter (put aligned run_put)
open V19AdaptiveInstructionLayer (sector)
open V19CoherentProofAligned (localPort widePort markers request)
open V19CoherentProofColumn (select)
open V19CoherentProofScatter (put)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.V19NPLocalResponse.insert_comp from V19NPLocalResponse

variable {d : ℕ} (B : Setup) (M : Machine) (dim : 2^B.p = d)
    (x : Bits B.c) (h : List (Bits B.k)) (lt : h.length < B.t) (c : List RawStep)

include lt in
theorem untouched :
    input B x h.length (h ++ [zeros B.k]) = input B x h.length h := by
  have len : (B.t-h.length)*B.k = B.k + (B.t-(h.length+1))*B.k := by
    have e : B.t-h.length = (B.t-(h.length+1))+1 := by omega
    rw [e,Nat.succ_mul,Nat.add_comm]
  simp only [input,bytes,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.length_append,
    List.length_cons,List.length_nil,of_zero,List.append_nil,List.append_assoc]
  rw [len,zeroes_add]

include lt in
theorem blank :
    widePort B M dim x h c (zeros B.k) = atState B M dim false x h.length h (request B c) := by
  unfold widePort atState traceWord
  rw [untouched B x h lt]

include lt in
theorem embedding :
    ∃ E : Fin (2^(B.p+B.k+bank B+2)) ↪ Fin (2^physical B M),
    (∀ v, (localPort B dim c v).trans E = widePort B M dim x h c v) ∧
    run (applyGates B M ⟨h.length,lt⟩) * insert E = insert E * run (layer (B.p+B.k) B.k) := by
  let i : Fin d := ⟨0,by rw [← dim]; positivity⟩
  let base := widePort B M dim x h c (zeros _) i
  let f := quantum B M h.length
  let e := quantum_width B M h.length
  let g := quantum_span B M ⟨h.length,lt⟩
  refine ⟨put f e g base,?_,run_put f e g base (layer (B.p+B.k) B.k)⟩
  intro v
  ext j : 1
  exact (aligned (V19CoherentProofAligned.sync B M dim x h lt c (zeros _) v i j) e g).2

include lt in
theorem active (W : V19SharedOpening.Word d d) (start : ∀ j, W.blank j = finProdFinEquiv (j,0))
    (fit : W.env ≤ B.k) (bound : W.gates.length ≤ B.k) :
    run (applyGates B M ⟨h.length,lt⟩) *
        insert (atState B M dim false x h.length h (request B (instructions W))) =
      ∑ a : Fin (2^W.env), insert (widePort B M dim x h (instructions W)
        (pad B.k ((basis W.env).symm a))) * slice W a := by
  obtain ⟨E,eq,law⟩ := embedding B M dim x h lt (instructions W)
  rw [← blank B M dim x h lt,← eq,← OwfCommit.V19NPLocalResponse.insert_comp,← Matrix.mul_assoc,law,Matrix.mul_assoc,
    localPort,V19CoherentProofColumn.select dim W start fit bound,Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Matrix.mul_assoc,OwfCommit.V19NPLocalResponse.insert_comp,← eq]

include lt in
theorem passive :
    run (applyGates B M ⟨h.length,lt⟩) *
        insert (atState B M dim false x h.length h (request B [])) =
      insert (widePort B M dim x h [] (zeros _)) := by
  obtain ⟨E,eq,law⟩ := embedding B M dim x h lt []
  rw [← blank B M dim x h lt,← eq,← OwfCommit.V19NPLocalResponse.insert_comp,← Matrix.mul_assoc,law,Matrix.mul_assoc,
    localPort,V19CoherentProofColumn.idle]

end

end OwfCommit.V19CoherentProofAction
