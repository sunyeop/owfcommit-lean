import OwfCommit.Simulation.Coherent.Action
import OwfCommit.Simulation.Coherent.Counter

/-! One measurement step including computation, selection, cleanup and counter increment, for active and idle queries. -/
namespace OwfCommit.CoherentSimulationStage

open ClassicalInteraction Matrix SimulatorCost FiniteGateSet
open VerifierInputWalk (Steps)
open VerifierInputLoad (instructions gatesOf cast_raw)
open CHVStartupWirePadding (pairBasis pairBasis_apply padWord run_pad_entry)
open RoundSchedulePlan (pad bytes Plan)
open StackProgramCode (Word)
open ProverResponseLaw (insert)
open CanonicalFlagCoordinates (basis_append_val)
open GateStream (rawStep)
open scoped Classical
open CoherentSimulationPad (zeros memory port port_basis port_inj ports widen widened_code entry slice pad_index)
open CoherentSimulationPlace (Map Sync)
open CoherentSimulationScatter (desc)
open GateStreamCodeLayer (sizeOfBank layer)
open GateStreamCodeLaw (program)
open UniformWordMachine (Machine)
open ReversibleOWF (qubits capacity registers compileAtWidth)
open CoherentSimulationShape (Setup bank reads outputs work localWidth workspace physical zeroes of_zero
  zeroes_add zeroes_len clock clock_length input input_length traceWord trace_length lead lead_length
  atState desc_state local_eq work_eq bits of_bits place)
open CircuitWiring (rename)
open CoherentSimulationPlace (finish)
open CoherentSimulationLayout
open StackProgramCompose (Outputs)
open UniformInverter (inputWord ClassicalCode)
open CoherentSimulationReport (payload payload_list answer)
open CoherentSimulationLoad (Ready)
open CoherentSimulationColumn (recorded)
open CoherentSimulationScatter (put aligned run_put)
open AdaptiveInstructionLayer (sector)
open CoherentSimulationAligned (localPort widePort markers request)
open CoherentSimulationColumn (select)
open CoherentSimulationScatter (put)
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
  rw [widePort,CoherentSimulationLoad.erase B M dim x lt.le len _ (ok.clean x h lt v)]
  rw [CoherentSimulationCounter.tick B M dim x ⟨h.length,lt⟩ len,state,List.length_append]
  rfl

include lt ok in
theorem one (size : Bounded B P) :
    run (stage B M ⟨h.length,lt⟩) * insert (state B M dim x h) =
      match (P x).word h with
      | none => insert (state B M dim x (h ++ [fun _ : Fin B.k => false]))
      | some W => ∑ i : Fin (2^W.env),
          insert (state B M dim x (h ++ [pad B.k ((basis W.env).symm i)])) * slice W i := by
  rw [stage,run_append,run_append,run_append,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]
  have prep := CoherentSimulationLoad.write B M dim x lt.le lt.le _ (ok.ask x h lt)
  rw [show state B M dim x h = atState B M dim false x h.length h (zeros _) from rfl,prep]
  have close := finish_step B M dim P x h lt ok
  cases status : (P x).word h with
  | none =>
    rw [status] at close
    simp only [gatesOf,Option.map_none,Option.getD_none] at close ⊢
    rw [CoherentSimulationAction.passive B M dim x h lt]
    exact close (zeros _)
  | some W =>
    obtain ⟨blank,fit,bound⟩ := size.bound x h lt W status
    rw [status] at close
    simp only [gatesOf,Option.map_some,Option.getD_some] at close ⊢
    rw [CoherentSimulationAction.active B M dim x h lt W blank fit bound,Matrix.mul_sum,Matrix.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Matrix.mul_assoc (run (load B M)),← Matrix.mul_assoc,close]

end

end OwfCommit.CoherentSimulationStage
