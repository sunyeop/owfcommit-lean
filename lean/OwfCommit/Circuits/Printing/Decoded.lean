import OwfCommit.Circuits.Printing.Resume

/-!
# Observations of the compiled classical reader

No frame-dependent bound on the remaining payload is needed.
The first two public bits select the operation.
-/
namespace OwfCommit.PrintedCircuit.Static.Window

open AdaptiveSender (Input input limit)
open CircuitModel (machine Interface)
open SharedOpeningProgram (Hardware)
open FreshAncilla (Simple generated_iff)
open CircuitStandard (Width width_iff)
open CircuitInverter (sized_iff)
open WordAlgorithmCalc (Computes)
open WordAlgorithmJoin (digits)
open FiniteGateSet (basis)
open CircuitDefer (blank)
open ClassicalInteraction ProverInstruments
open FreshAncilla (action)
open CircuitFreshSender (binary discard)
open CircuitContinuation (Equivalent)
open CompiledViews (withReference)
open NativeSenderOpening (readEffect)
open SharedOpening (decodeReport)

open SenderMachine (Query)
open AdaptiveSender (address)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 2800

namespace Box

variable (A : Origin) (B : Box A.data) (n : ℕ) (w : Message)

def sending :=
  action ((install A B .bit).operations n w) ((install A B .bit).ok n w)
    (fun h => decodeReport ((install A B .bit).answer n (w ++ address h)))

def deciding :=
  binary ((install A B .bit).operations n w) ((install A B .bit).ok n w)
    (fun h => ((install A B .bit).answer n (w ++ address h)).headD false)

def preparing := discard ((install A B .bit).operations n w) ((install A B .bit).ok n w)

section Bit
variable (next : w.take 2 ≠ [false,false]) (flag : Mode.bit.test w = false)
    (len : 2 ≤ w.length)

include next flag len

theorem sending_run (ρ : State (2^A.data n)) :
    (B.move (B.clip n w)).run ρ = (sending A B n w).run ρ := by
  rw [move_eq]
  exact (later A B n w .bit next flag len).run ρ

theorem sending_joint : Equivalent (B.move (B.clip n w)) (sending A B n w) := by
  rw [move_eq]
  exact (later A B n w .bit next flag len).equivalent

theorem preparing_apply (ρ : Operator (2^A.data n)) :
    (B.forget (B.clip n w)).apply ρ = (preparing A B n w).apply ρ := by
  rw [forget_eq]
  exact (later A B n w .bit next flag len).trace ρ

theorem preparing_joint (r : ℕ) (ρ : Operator (2^A.data n*r)) :
    (withReference (B.forget (B.clip n w)) r).apply ρ =
      (withReference (preparing A B n w) r).apply ρ := by
  rw [forget_eq]
  exact (later A B n w .bit next flag len).trace_joint r ρ

theorem deciding_effect (b : Bool) :
    readEffect (B.two (B.clip n w)) b = readEffect (deciding A B n w) b := by
  rw [two_eq]
  exact (later A B n w .bit next flag len).effect b

theorem deciding_joint (b : Bool) {r : ℕ} (ρ : JointOperator (2^A.data n) r) :
    (B.two (B.clip n w)).branch b ρ = (deciding A B n w).branch b ρ := by
  rw [two_eq]
  exact (later A B n w .bit next flag len).test b ρ

end Bit

section Graph
variable (next : w.take 2 ≠ [false,false]) (flag : Mode.graph.test w = false)
    (len : 2 ≤ w.length)

include next flag len

theorem graph_run (ρ : State (2^A.data n)) :
    (B.move (B.clip n w)).run ρ = (CircuitFreshGraph.measured (install A B .graph) n w).run ρ := by
  rw [move_eq]
  exact (later A B n w .graph next flag len).run ρ

theorem graph_joint :
    Equivalent (B.move (B.clip n w)) (CircuitFreshGraph.measured (install A B .graph) n w) := by
  rw [move_eq]
  exact (later A B n w .graph next flag len).equivalent

end Graph
end Box
end
end OwfCommit.PrintedCircuit.Static.Window
