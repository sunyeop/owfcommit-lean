import OwfCommit.Circuits.Printing.FixedBit

/-!
# Printing both gate lists of a finite bit sender

The hardware loader may time out or reject either the boot word or any
query. Such failures, as well as the observer failure behavior, are
included before the receiver's coins and stopping rule are chosen.
-/
namespace OwfCommit.PrintedCircuit.Static.Window

open NativeSenderOpening ProverInstruments ClassicalInteraction
open AdaptiveSender (build)
open CircuitFreshSender (initial)
open CircuitModel (machine Network Interface)
open FrontierCircuit (Device)
open CircuitModel.BitPrefix (law)
open SenderMachine (Query)
open NPRowCodec (encodeNat)
open HonestImplementationTiming (Efficient)
open SharedOpeningProgram (Hardware)
open WordAlgorithmGrowth (Poly)
open ProtocolConstructionEndpoint (protocol)
open LengthNormalization (Secure)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 530000
set_option maxRecDepth 3400

namespace FixedBit

private theorem sender_shape (I : Interface) (n : ℕ) :
    I.sender n =
      AdaptiveSender.build (I.source n).port.initial
        (fun j t z => let w := (Query.send n j t z).encode;
          I.sendOn n w (I.select n (I.memory n) w))
        (fun t z => (I.select n (I.memory n) (Query.prepare n t z).encode).1.discard)
        (I.label n)
        (fun t z => let w := (Query.read n t z).encode;
          I.readOn n w (I.select n (I.memory n) w)) := rfl

theorem lift (M : Hardware) (C : Copy (Boot.source M)) (h : C.Matches)
    (B : Box C.origin.data) (g : B.Realizes M .bit) (P : BitProtocol) :
    SameOpening P (machine M).sender (game ⟨C.origin,B⟩) := by
  let A : FixedBit := ⟨C.origin,B⟩
  suffices ∀ n live, law ((machine M).sender n) P n live = law (A.game n) P n live ∧
      ∀ b, OpeningMixture.score (test ((machine M).sender n) P n live) P n b =
        OpeningMixture.score (test (A.game n) P n live) P n b from
    ⟨fun n t => (this n t).1,fun n t => (this n t).2⟩
  intro n live
  rw [sender_shape,game]
  apply AdaptiveSender.congr
  · exact (Origin.state_boot M h n).symm
  · intro j _ t z ρ
    exact g.send n (Query.send n j t z).encode ρ
  · intro t z ρ
    exact g.prepare n (Query.prepare n t z).encode ρ
  · intro t z i _
    simp only [Interface.label,label,A,g.first]
  · intro t z
    exact g.read n (Query.read n t z).encode

theorem raise (M : Hardware) :
    ∃ A : FixedBit, A.first.data = Boot.data M ∧ A.later.Realizes M .bit ∧
      ∀ P, SameOpening P (SenderMachine.interpreter.circuit P M) A.game := by
  obtain ⟨C,h⟩ := Copy.compile (Boot.source M)
  obtain ⟨B,g⟩ := realize M .bit C.origin.data_width
  refine ⟨⟨C.origin,B⟩,rfl,g,?_⟩
  intro P
  rw [← funext (CircuitModel.machine_sender M P)]
  exact lift M C h B g P

theorem device (A : FixedBit) (P : BitProtocol) (p : Poly id P.rounds) :
    ∃ D : FrontierCircuit.Device, SameOpening P A.game D.denote.sender := by
  obtain ⟨D,h⟩ := CircuitFreshParticipant.compile P A.install p
  exact ⟨D,(A.install_same P).trans
    ⟨fun n l => (h.retained n l).symm,fun n l b => (h.scores n l b).symm⟩⟩

theorem lower (A : FixedBit) (P : BitProtocol) (p : Poly id P.rounds) :
    ∃ M : Hardware, SameOpening P A.game (SenderMachine.interpreter.circuit P M) := by
  obtain ⟨D,h⟩ := A.device P p
  obtain ⟨M,g⟩ := D.sender P p
  exact ⟨M,h.trans ⟨fun n t => (g n t).1,fun n t => (g n t).2.1⟩⟩

end FixedBit
end
end OwfCommit.PrintedCircuit.Static.Window
