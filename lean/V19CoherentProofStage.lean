import V19CoherentProofAction
import V19CoherentProofCounter

/-! One measurement step including computation, selection, cleanup and counter increment, for active and idle queries. -/
namespace OwfCommit.V19CoherentProofStage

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

variable {d : ℕ} (B : Setup) (M : Machine) (dim : 2^B.p = d)
    (P : Bits B.c → Plan d B.k)

structure Bounded : Prop where
  bound : ∀ (x : Bits B.c) (h : List (Bits B.k)), h.length < B.t →
    ∀ W, (P x).word h = some W → (∀ i, W.blank i = finProdFinEquiv (i,0)) ∧
      W.env ≤ B.k ∧ W.gates.length ≤ B.k

structure ComputesPlan : Prop where
  ask : ∀ (x : Bits B.c) (h : List (Bits B.k)), h.length < B.t →
    Ready B M x h.length h (request B (gatesOf ((P x).word h)))
  clean : ∀ (x : Bits B.c) (h : List (Bits B.k)), h.length < B.t →
    ∀ v, Ready B M x h.length (h ++ [v]) (request B (gatesOf ((P x).word h)))
  done : ∀ (x : Bits B.c) (h : List (Bits B.k)), h.length = B.t →
    Ready B M x B.t h (answer B ((P x).accept h))

def state (dim : 2^B.p = d) (x : Bits B.c) (h : List (Bits B.k)) :=
  atState B M dim false x h.length h (zeros _)

variable (x : Bits B.c) (h : List (Bits B.k)) (lt : h.length < B.t) (ok : ComputesPlan B M P)

include lt ok in
theorem finish_step (v : Bits B.k) :
    run (advance B M ⟨h.length,lt⟩) *
      (run (load B M) * insert (widePort B M dim x h (gatesOf ((P x).word h)) v)) =
      insert (state B M dim x (h ++ [v])) := by
  have len : (h ++ [v]).length ≤ B.t := by simpa using lt
  rw [widePort,V19CoherentProofLoad.erase B M dim x lt.le len _ (ok.clean x h lt v)]
  rw [V19CoherentProofCounter.tick B M dim x ⟨h.length,lt⟩ len,state,List.length_append]
  rfl

include lt ok in
theorem one (size : Bounded B P) :
    run (stage B M ⟨h.length,lt⟩) * insert (state B M dim x h) =
      match (P x).word h with
      | none => insert (state B M dim x (h ++ [fun _ : Fin B.k => false]))
      | some W => ∑ i : Fin (2^W.env),
          insert (state B M dim x (h ++ [pad B.k ((basis W.env).symm i)])) * slice W i := by
  rw [stage,run_append,run_append,run_append,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]
  have prep := V19CoherentProofLoad.write B M dim x lt.le lt.le _ (ok.ask x h lt)
  rw [show state B M dim x h = atState B M dim false x h.length h (zeros _) from rfl,prep]
  have close := finish_step B M dim P x h lt ok
  cases status : (P x).word h with
  | none =>
    rw [status] at close
    simp only [gatesOf,Option.map_none,Option.getD_none] at close ⊢
    rw [V19CoherentProofAction.passive B M dim x h lt]
    exact close (zeros _)
  | some W =>
    obtain ⟨blank,fit,bound⟩ := size.bound x h lt W status
    rw [status] at close
    simp only [gatesOf,Option.map_some,Option.getD_some] at close ⊢
    rw [V19CoherentProofAction.active B M dim x h lt W blank fit bound,Matrix.mul_sum,Matrix.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Matrix.mul_assoc (run (load B M)),← Matrix.mul_assoc,close]

end

end OwfCommit.V19CoherentProofStage
