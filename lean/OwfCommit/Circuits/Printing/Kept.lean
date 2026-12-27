import OwfCommit.Circuits.Printing.Realize

/-!
# The surviving memory of both classes of physical calls

The laws include selected branches and arbitrary reference inputs.
Classical reports, abort, and the retained posterior state are compared
in the original classical control interface.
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

open CircuitModel (physical)
open NPRowCodec (encodeNat)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 490000
set_option maxRecDepth 3300

namespace Box.Realizes

variable {q : ℕ → ℕ} {M : Hardware} {B : Box q}


private theorem bit (n d : ℕ) (w : Message) {m : ℕ} (i : Fin (2^m)) :
    (machine M).result n ((machine M).select n d w).2 (w ++ encodeNat i.val) =
      Mode.bit.report M n d w ((basis _).symm i) := by
  simp only [Mode.report,Mode.raw,Equiv.apply_symm_apply]

section Sender
variable (H : B.Realizes M .bit) (n : ℕ) (w : Message)
include H

theorem send (ρ : State (2^q n)) :
    ((machine M).sendOn n w ((machine M).select n (2^q n) w)).run ρ =
      (B.move (B.clip n w)).run ρ := by
  obtain ⟨S,p,a⟩ := H.later n w
  rw [Box.move_eq,Interface.sendOn,p]
  refine Eq.trans ?_ (a.run ρ)
  exact Packet.measure_eq S _ (decodeReport ∘ Mode.bit.report M n (2^q n) w)
    (fun i => congrArg decodeReport (bit (M := M) n (2^q n) w i)) ρ

theorem send_joint :
    Equivalent ((machine M).sendOn n w ((machine M).select n (2^q n) w))
      (B.move (B.clip n w)) := by
  obtain ⟨S,p,a⟩ := H.later n w
  rw [Box.move_eq,Interface.sendOn,p]
  intro r K z ρ
  refine Eq.trans ?_ (a.equivalent K z ρ)
  exact Packet.equivalent S _
    (decodeReport ∘ Mode.bit.report M n (2^q n) w)
    (fun i => congrArg decodeReport (bit (M := M) n (2^q n) w i)) K z ρ

theorem prepare (ρ : Operator (2^q n)) :
    ((machine M).select n (2^q n) w).1.discard.apply ρ =
      (B.forget (B.clip n w)).apply ρ := by
  obtain ⟨S,p,a⟩ := H.later n w
  rw [Box.forget_eq,p,Packet.discard_eq]
  exact a.trace ρ

theorem prepare_joint (r : ℕ) (ρ : Operator (2^q n*r)) :
    (withReference ((machine M).select n (2^q n) w).1.discard r).apply ρ =
      (withReference (B.forget (B.clip n w)) r).apply ρ := by
  obtain ⟨S,p,a⟩ := H.later n w
  rw [Box.forget_eq,p,Packet.discard_joint]
  exact a.trace_joint r ρ

theorem read :
    readEffect ((machine M).readOn n w ((machine M).select n (2^q n) w)) true =
      readEffect (B.two (B.clip n w)) true := by
  obtain ⟨S,p,a⟩ := H.later n w
  rw [Box.two_eq,Interface.readOn,p]
  refine Eq.trans ?_ (a.effect true)
  exact Packet.test_eq S _ (fun h => (Mode.bit.report M n (2^q n) w h).headD false)
    (fun i => congrArg (fun x : Message => x.headD false) (bit (M := M) n (2^q n) w i))

theorem read_joint (b : Bool) {r : ℕ} (ρ : JointOperator (2^q n) r) :
    ((machine M).readOn n w ((machine M).select n (2^q n) w)).branch b ρ =
      (B.two (B.clip n w)).branch b ρ := by
  obtain ⟨S,p,a⟩ := H.later n w
  rw [Box.two_eq,Interface.readOn,p]
  refine Eq.trans ?_ (a.test b ρ)
  exact Packet.test_joint S _ (fun h => (Mode.bit.report M n (2^q n) w h).headD false)
    (fun i => congrArg (fun x : Message => x.headD false) (bit (M := M) n (2^q n) w i)) b ρ

end Sender

section Graph
variable (H : B.Realizes M .graph) (n : ℕ) (w : Message)
include H

theorem graph (ρ : State (2^q n)) :
    ((machine M).act n (2^q n) w).run ρ = (B.move (B.clip n w)).run ρ := by
  obtain ⟨S,p,a⟩ := H.later n w
  rw [Box.move_eq,Interface.act,Interface.actOn,p]
  refine Eq.trans ?_ (a.run ρ)
  exact Packet.measure_eq S _ (decodeReport ∘ Mode.graph.report M n (2^q n) w) (fun _ => rfl) ρ

theorem graph_joint :
    Equivalent ((machine M).act n (2^q n) w) (B.move (B.clip n w)) := by
  obtain ⟨S,p,a⟩ := H.later n w
  rw [Box.move_eq,Interface.act,Interface.actOn,p]
  intro r K z ρ
  refine Eq.trans ?_ (a.equivalent K z ρ)
  exact Packet.equivalent S _
    (decodeReport ∘ Mode.graph.report M n (2^q n) w) (fun _ => rfl) K z ρ

end Graph
end Box.Realizes
end
end OwfCommit.PrintedCircuit.Static.Window
