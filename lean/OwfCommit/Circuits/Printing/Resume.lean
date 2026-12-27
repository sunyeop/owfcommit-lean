import OwfCommit.Circuits.Printing.Reserve
import OwfCommit.Circuits.Printing.Aligned
import OwfCommit.Circuits.Ancillas.SenderLaw
import OwfCommit.Circuits.Ancillas.GraphFamily

/-!
# Retained positions of the assembled family

The numerical address contains a fixed high bit and two low padding
bits. The graph observer sees the unmodified measurement string. A
loaded operation therefore has the original labels on every used row,
even when the received word has already filled the inspection window.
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

open AdaptiveSender (address)
open CircuitFreshSender (initial)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 470000
set_option maxRecDepth 3000

namespace Box

variable (A : Origin) (B : Box A.data) (n : ℕ) (w : Message)

def feedback (f : Mode) {m : ℕ} (h : Bits m) : Message :=
  (install A B f).answer n (w ++ match f with
    | .bit => address h
    | .graph => List.ofFn h)

theorem bit_rows (flag : Mode.bit.test w = false) (enough : 2 ≤ w.length) :
    Aligned (B.call (B.clip n w)) (wrapped .bit (B.call (B.clip n w)))
      (B.answer (B.clip n w)) (feedback A B n w .bit) := by
  let S := B.call (B.clip n w)
  refine ⟨Marker.index S,⟨Marker.column_index S,Marker.outside_range S⟩,?_⟩
  intro i
  change (install A B .bit).answer n
    (w ++ address ((basis _).symm (basis (S.work+1) (Tag.mark ((basis S.work).symm i))))) = _
  rw [Equiv.symm_apply_apply]
  exact install_answer A B .bit n w flag enough ((basis _).symm i)

theorem graph_rows (flag : Mode.graph.test w = false) (enough : 2 ≤ w.length) :
    Aligned (B.call (B.clip n w)) (wrapped .graph (B.call (B.clip n w)))
      (B.answer (B.clip n w)) (feedback A B n w .graph) := by
  refine ⟨Function.Embedding.refl _,⟨fun i => rfl,?_⟩,?_⟩
  · intro i h
    exact (h ⟨i,rfl⟩).elim
  · intro i
    exact install_answer A B .graph n w flag enough ((basis _).symm i)

theorem later (f : Mode) (next : w.take 2 ≠ [false,false])
    (flag : f.test w = false) (enough : 2 ≤ w.length) :
    Aligned (B.call (B.clip n w)) (loaded A B f n w)
      (B.answer (B.clip n w)) (feedback A B n w f) := by
  rw [load_next A B f n w next]
  cases f with
  | bit => exact bit_rows A B n w flag enough
  | graph => exact graph_rows A B n w flag enough

theorem seed :
    A.state n = initial
      ((install A B .bit).operations n (SenderMachine.Query.source n).encode)
      ((install A B .bit).ok n (SenderMachine.Query.source n).encode) := by
  rw [A.state_eq]
  exact congrArg (fun S : Simple (A.data n) => initial S.body S.valid)
    (load_source A B .bit n).symm

end Box
end
end OwfCommit.PrintedCircuit.Static.Window
