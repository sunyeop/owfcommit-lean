import OwfCommit.Circuits.Transcript.ActionTrace

/-!
# End of a recorded round

A commitment abort goes straight to the abort call. Otherwise the
challenge is observed first, and a missing or malformed challenge also
takes the abort call. The opening packet is bounded from the actual
saved transcript for each of the two successful responses.
-/
namespace OwfCommit.TranscriptCircuit.Records

open ClassicalInteraction MatrixGuess InstrumentComposition MatrixSessionHybrid
open GuessCircuitCost (Round)
open FrontierCircuit (Device)
open AdaptiveVerifierProgram (History request)
open AdaptiveVerifierTree (cycleMessage fullMessage)
open TranscriptBridge (attach monitor_attach)
open TranscriptBridge.Terminal (Agrees Write delayed)
open TranscriptBridge.Terminal.Reach (budget)
open HonestImplementationTiming (Protocol)
open CircuitModel.NandVerifier.Reach (request_length phaseLimit delivery_length
  cycle_length full_length)
open VerifierQuerySize (traceLimit)
open TranscriptBuffer HamiltonianProtocol VerifiedSimulation
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 3000

open private OwfCommit.VerifiedSimulation.Replies.measuredReply from OwfCommit.Simulation.VerifiedSimulation

variable {A B : Device} {J : Round} {k U L : ℕ} {w : Write (2^k)} {P : BitProtocol}
  (H : Records A B J k w L) (E : Protocol P)
  (le : budget (A.denote.retime J.size) J E U ≤ L)
  (a : Fin (2^k))

local notation "A₀" => A.denote.retime J.size
local notation "J₁" => wider k J
local notation "B₁" => B.denote.retime (J₁).size
local notation "W₀" => delayed A₀ J P w
local notation "W₁" => B.denote.verifier P J₁

include H le

theorem abort (hist : History J.h) (saved : Edge.Saved A₀ J P U hist) :
    Agrees ((W₀).abortView hist) ((W₁).abortView hist) () a a := by
  let q := request J hist .abort
  let l := phaseLimit J U (traceLimit U ((A₀).cap J.n) (P.rounds J.n)) (Trial.limit A₀ J E U)
  have low : 2 ≤ l := by unfold l phaseLimit; omega
  have len : q.encode.length ≤ L :=
    (request_length (J := J) (p := .abort) saved low).trans le
  intro r ρ
  exact (monitor_attach (fun _ => w q.encode) ((A₀).terminal q) () a ρ).trans
    (Wire.terminal (A := A₀) (B := B₁) (q := q) (f := w q.encode) (H hist .abort len) a ρ).symm

theorem delivery (hist : History J.h) (saved : Edge.Saved A₀ J P U hist)
    (y : Message) (bound : y.length ≤ Trial.limit A₀ J E U) :
    Agrees ((W₀).deliver hist y) ((W₁).deliver hist y) () a a := by
  let q := request J hist (.deliver y)
  have len : q.encode.length ≤ L :=
    (request_length (J := J) (p := .deliver y) saved (delivery_length bound J _ _)).trans le
  intro r ρ
  exact (monitor_attach (fun _ => w q.encode) ((A₀).terminal q) () a ρ).trans
    (Wire.terminal (A := A₀) (B := B₁) (q := q) (f := w q.encode)
      (H hist (.deliver y) len) a ρ).symm

theorem challenge (hist : History J.h) (saved : Edge.Saved A₀ J P U hist)
    (c : Option Bool) {r : ℕ} (ρ : JointOperator J.d r) :
    ((W₁).pre.challenge hist).branch c (attach a ρ) =
    attach a (((A₀).challenge (request J hist .challenge)).branch c ρ) := by
  let q := request J hist .challenge
  let l := phaseLimit J U (traceLimit U ((A₀).cap J.n) (P.rounds J.n)) (Trial.limit A₀ J E U)
  have low : 2 ≤ l := by unfold l phaseLimit; omega
  have len : q.encode.length ≤ L :=
    (request_length (J := J) (p := .challenge) saved low).trans le
  exact Wire.challenge (A := A₀) (B := B₁) (q := q) (f := id) (H hist .challenge len) a ρ c

local notation "left" => (W₀).replies J.graph
local notation "right" => (W₁).replies J.graph

theorem close (guess : Option (Relabeling J.h)) (C : Cycle J.h)
    (tapes : CycleTapes P J.n C) (t : Edge.HistoryFlag J)
    (saved : Edge.Saved A₀ J P U t.1) :
    Agrees (OwfCommit.VerifiedSimulation.Replies.measuredReply left guess C tapes t)
      (OwfCommit.VerifiedSimulation.Replies.measuredReply right guess C tapes t) true a a := by
  intro r ρ
  have stop (σ : JointOperator J.d r) :
      ((left).abortView t.1).branch () (attach a σ) = ((right).abortView t.1).branch () (attach a σ) :=
    abort H E le a t.1 saved r σ
  have full (π : Relabeling J.h) (σ : JointOperator J.d r) :
      ((left).full π C tapes t.1).branch () (attach a σ) =
      ((right).full π C tapes t.1).branch () (attach a σ) :=
    delivery H E le a t.1 saved (fullMessage P J π C tapes t.1)
      (full_length E (J := J) saved π C tapes) r σ
  have cycle (σ : JointOperator J.d r) :
      ((left).cycle C tapes t.1).branch () (attach a σ) =
      ((right).cycle C tapes t.1).branch () (attach a σ) :=
    delivery H E le a t.1 saved (cycleMessage P J C tapes t.1)
      (cycle_length E (J := J) saved C tapes) r σ
  simp only [OwfCommit.VerifiedSimulation.Replies.measuredReply]
  split
  · cases guess <;> simp only [mark_branch,stop]
  · rw [thenBranch_branch,thenBranch_branch]
    apply Finset.sum_congr rfl
    intro c _
    have first : ((W₀).pre.challenge t.1).branch c (attach a ρ) =
        attach a (((A₀).challenge (request J t.1 .challenge)).branch c ρ) :=
      monitor_attach (fun _ => id) ((A₀).challenge (request J t.1 .challenge)) c a ρ
    rw [first,challenge H E le a t.1 saved c ρ]
    rcases c with _ | (_ | _) <;> cases guess <;> simp only [mark_branch,stop,full,cycle]

end
end OwfCommit.TranscriptCircuit.Records
