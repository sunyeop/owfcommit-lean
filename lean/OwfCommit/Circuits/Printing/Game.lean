import OwfCommit.Circuits.Printing.Port

/-!
# Collapse binding for senders presented directly by native circuits

All quantum operations below use the rows of the original basis-input
unitary. The coherent opening label is computed without measuring the
opening register. Compilation preserves the sender circuit itself and
therefore every receiver stopping rule and both opening scores.
-/
namespace OwfCommit.PrintedCircuit.Static.Sender

open NativeSenderOpening ProverInstruments ClassicalInteraction
open AdaptiveSender (address build)
open CircuitFreshSender (initial)
open SharedOpening (blankState decodeReport)
open InverterGateError (evolve)
open SenderMachine (Query)
open NPRowCodec (encodeNat)
open HonestImplementationTiming (Efficient)
open CircuitFreshParticipant (Physical)
open CircuitModel.BitPrefix (law)
open CanonicalCircuit (OWF)
open ProtocolConstructionEndpoint (protocol)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 380000
set_option maxRecDepth 2900

variable (A : Sender)

def send (n j : ℕ) (t : Transcript) (c : Message) :=
  let w := (Query.send n j t c).encode
  A.move n w (fun h => decodeReport (A.answer n (w ++ address h)))

def opening (n : ℕ) (t : Transcript) (c : Message) :=
  A.forget n (Query.prepare n t c).encode

def coherent (n : ℕ) (t : Transcript) (c : Message) (i : ℕ) : Bool × Message :=
  let z := A.answer n ((Query.label n t c).encode ++ encodeNat i)
  (z.headD false,z.drop 1)

def decision (n : ℕ) (t : Transcript) (c : Message) :=
  let w := (Query.read n t c).encode
  A.two n w (fun h => (A.answer n (w ++ address h)).headD false)

def game (n : ℕ) : Circuit :=
  let w := (Query.source n).encode
  build (evolve (A.forget n w) (blankState 0)) (A.send n)
    (A.opening n) (A.coherent n) (A.decision n)

theorem game_eq (n : ℕ) : A.game n = A.install.circuit n := by
  have s : A.send n = A.install.send n := by
    funext j t c
    simp only [send,move_eq]
    rfl
  have p : A.opening n = A.install.prepare n :=
    funext fun t => funext fun c => A.forget_eq n (Query.prepare n t c).encode
  have d : A.decision n = A.install.distinguish n := by
    funext t c
    simp only [decision,two_eq]
    rfl
  simp only [game,s,p,d,forget_eq]
  rfl

theorem stopped (P : BitProtocol) (n : ℕ) (live : Transcript → Bool) :
    law (A.game n) P n live = law (A.install.circuit n) P n live ∧
    ∀ b, OpeningMixture.score (test (A.game n) P n live) P n b =
      OpeningMixture.score (test (A.install.circuit n) P n live) P n b := by
  rw [A.game_eq]
  exact ⟨rfl,fun _ => rfl⟩

def interpreter : Interpreter where
  Program := Sender
  circuit _ A n := A.game n

def execution : ExecutionModel :=
  (interpreter.semantics Efficient (fun _ _ _ => true)).execution

theorem binding (P : BitProtocol)
    (h : CollapseBinding CircuitFreshParticipant.execution P) : CollapseBinding execution P := by
  intro B
  change Sender at B
  have e : (fun n => (execution.openingTest P B n).signedGap P n) =
      (fun n => (CircuitFreshParticipant.execution.openingTest P B.install n).signedGap P n) := by
    funext n
    change (test (B.game n) P n (fun _ => true)).signedGap P n = _
    rw [B.game_eq]
    rfl
  have u := h B.install
  simp only [show ∀ n, (execution.openingTest P B n).signedGap P n =
    (CircuitFreshParticipant.execution.openingTest P B.install n).signedGap P n from
      fun n => congrFun e n]
  exact u

theorem secure {d : ℕ → ℕ} {f : FunctionFamily d} (h : OWF f) :
    CollapseBinding execution (protocol h.secure) ∧
      ∀ B : Sender, Physical (protocol h.secure) B.install :=
  ⟨binding _ (CircuitFreshParticipant.secure h.secure).1,
    fun B => (CircuitFreshParticipant.secure h.secure).2 B.install⟩

end
end OwfCommit.PrintedCircuit.Static.Sender
