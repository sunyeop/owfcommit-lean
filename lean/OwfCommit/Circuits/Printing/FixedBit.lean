import OwfCommit.Circuits.Printing.Kept
import OwfCommit.Circuits.Printing.Decoded
import OwfCommit.Circuits.Ancillas.Sender

/-!
# Commitments with one initial and one reusable circuit

The second circuit is measured only on the work suffix. A classical
label function of a basis index specifies the coherent opening. Both
scores are compared before taking their difference.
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

/--
Initialize the sender once, then reuse a single continuation circuit on
the same private register throughout the protocol.
-/
structure FixedBit where
  first : Origin
  later : Box first.data

/--
For every security parameter and public stopping predicate, the retained
distribution and both opening scores agree separately.
-/
structure SameOpening (P : BitProtocol) (A B : ℕ → Circuit) : Prop where
  retained : ∀ n live, law (A n) P n live = law (B n) P n live
  scores : ∀ n live b, OpeningMixture.score (test (A n) P n live) P n b =
    OpeningMixture.score (test (B n) P n live) P n b

namespace SameOpening
variable {P : BitProtocol} {A B C : ℕ → Circuit} (h : SameOpening P A B)
include h

theorem symm : SameOpening P B A :=
  ⟨fun n t => (h.retained n t).symm,fun n t b => (h.scores n t b).symm⟩

theorem trans (g : SameOpening P B C) : SameOpening P A C :=
  ⟨fun n t => (h.retained n t).trans (g.retained n t),
    fun n t b => (h.scores n t b).trans (g.scores n t b)⟩

/-- Equality of the two opening scores implies equality of the signed gap. -/
theorem gap (n : ℕ) (live : Transcript → Bool) :
    (test (A n) P n live).signedGap P n = (test (B n) P n live).signedGap P n := by
  change OpeningMixture.score _ P n false - OpeningMixture.score _ P n true = _
  rw [h.scores n live false,h.scores n live true]
  rfl

end SameOpening

namespace FixedBit
variable (A : FixedBit)

def send (n j : ℕ) (t : Transcript) (c : Message) :=
  A.later.move (A.later.clip n (Query.send n j t c).encode)

def prepare (n : ℕ) (t : Transcript) (c : Message) :=
  A.later.forget (A.later.clip n (Query.prepare n t c).encode)

def label (n : ℕ) (t : Transcript) (c : Message) (i : ℕ) : Bool × Message :=
  let z := A.later.first n ((Query.label n t c).encode ++ encodeNat i)
  (z.headD false,z.drop 1)

def decision (n : ℕ) (t : Transcript) (c : Message) :=
  A.later.two (A.later.clip n (Query.read n t c).encode)

def game (n : ℕ) : Circuit :=
  AdaptiveSender.build (A.first.state n) (A.send n) (A.prepare n) (A.label n) (A.decision n)

def interpreter : Interpreter where
  Program := FixedBit
  circuit _ A n := A.game n

def execution : ExecutionModel :=
  (interpreter.semantics Efficient (fun _ _ _ => true)).execution

def install := Box.install A.first A.later .bit

theorem install_same (P : BitProtocol) :
    SameOpening P A.game A.install.circuit := by
  suffices ∀ n live, law (A.game n) P n live = law (A.install.circuit n) P n live ∧
      ∀ b, OpeningMixture.score (test (A.game n) P n live) P n b =
        OpeningMixture.score (test (A.install.circuit n) P n live) P n b from
    ⟨fun n t => (this n t).1,fun n t => (this n t).2⟩
  intro n live
  rw [game,CircuitFreshParticipant.Family.circuit]
  apply AdaptiveSender.congr
  · exact Box.seed A.first A.later n
  · intro j _ t c ρ
    exact Box.sending_run A.first A.later n (Query.send n j t c).encode
      (by change [false,true] ≠ [false,false]; decide) rfl (Nat.succ_le_succ (Nat.succ_pos _)) ρ
  · intro t c ρ
    exact Box.preparing_apply A.first A.later n (Query.prepare n t c).encode
      (by change [false,true] ≠ [false,false]; decide) rfl (Nat.succ_le_succ (Nat.succ_pos _)) ρ
  · intro t c i _
    unfold label CircuitFreshParticipant.Family.label install
    rw [Box.install_first A.first A.later .bit n _ rfl]
  · intro t c
    exact Box.deciding_effect A.first A.later n (Query.read n t c).encode
      (by change [true,false] ≠ [false,false]; decide) rfl (Nat.succ_le_succ (Nat.succ_pos _)) true

end FixedBit
end
end OwfCommit.PrintedCircuit.Static.Window
