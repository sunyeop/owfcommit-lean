import OwfCommit.CircuitTheorems

/-!
# Reading the whole measured suffix, including a full public input
-/
namespace OwfCommit.FullReadoutChecks

open PrintedCircuit.Static.Window
open PrintedCircuit.Static (Panel)
open CircuitModel.BitPrefix (law)
open CircuitContinuation (Equivalent)
open UniformTuringMachine (Runs)
open SharedOpeningProgram (Hardware)
open SharedOpening (decodeReport)
open CanonicalCircuit (OWF)
open ProtocolConstructionEndpoint (protocol)
open WordAlgorithmGrowth (Poly)
open NativeSenderOpening ClassicalInteraction ProverInstruments

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 560000
set_option maxRecDepth 3600

section Calls
variable {q : ℕ → ℕ} (B : Box q) (x : B.Domain) (h : Bits (B.extra x))

example : @Runs B.observer.State B.observer.start B.observer.table
    (word x ++ List.ofFn h) (B.out x h) (B.observer.clock x.n) :=
  B.fullObserver_runs x h

example (i : B.Outcome x) : (B.fullMove x).report i =
    decodeReport (B.out x (B.label x i)) := rfl

example (e : x.w.length = B.window x.n) :
    B.mask.out x h = B.out x (CircuitDefer.blank _) := by
  change B.answer x h = _
  rw [Box.answer,ite_eq_right (Nat.not_lt.mpr e.ge)]

example (G : Panel B.circuit) : B.fullActual G x h ≤ B.fullTime G x.n :=
  B.fullActual_le G x h

example {L : ℕ → ℕ} (b : Poly id L) : ∃ T, B.Compares T L := B.extend b

variable {T : Box q} {L : ℕ → ℕ} (g : B.Compares T L)
  (n : ℕ) (w : Message) (a : w.length < L n)

include g a

example : Equivalent (B.fullMove (B.clip n w)) (T.move (T.clip n w)) :=
  g.equivalent n w a

example (r : ℕ) (ρ : Operator (2^q n*r)) :
    (CompiledViews.withReference (B.forget (B.clip n w)) r).apply ρ =
      (CompiledViews.withReference (T.forget (T.clip n w)) r).apply ρ :=
  g.trace_joint n w a r ρ

example (r : ℕ) (b : Bool) (ρ : JointOperator (2^q n) r) :
    (B.fullTwo (B.clip n w)).branch b ρ = (T.two (T.clip n w)).branch b ρ :=
  g.test n w a b ρ

end Calls

variable {d : ℕ → ℕ} {f : FunctionFamily d} (h : OWF f) (A : FixedBit)
local notation "P" => protocol h.secure

example : ∃ U, Poly id U ∧ Responses P U :=
  (CircuitTheorems.commitments_and_zk h).full.replies

example (M : Hardware) :
    ∃ B : FixedBit, ∀ Q, SameOpening Q (SenderMachine.interpreter.circuit Q M) B.full := by
  obtain ⟨B,_,s⟩ := FixedBit.full_reader_of_finite M
  exact ⟨B,s⟩

example : ∃ M : Hardware, ∀ n live,
    law (A.full n) P n live = law (SenderMachine.interpreter.circuit P M n) P n live ∧
    ∀ b, OpeningMixture.score (test (A.full n) P n live) P n b =
      OpeningMixture.score (test (SenderMachine.interpreter.circuit P M n) P n live) P n b := by
  obtain ⟨M,s⟩ := (CircuitTheorems.commitments_and_zk h).full.finite A
  exact ⟨M,fun n live => ⟨s.retained n live,s.scores n live⟩⟩

example (F : Panel A.first.circuit) (G : Panel A.later.circuit)
    (n : ℕ) (s : A.Session P n) :
    A.fullCharge F G P n s ≤ A.fullBudget F G P n :=
  A.fullSession F G P n s

example : CollapseBinding FixedExecution.execution P ↔
    CollapseBinding FixedBit.fullExecution P :=
  (CircuitTheorems.commitments_and_zk h).full.binding

example : CollapseBinding FixedBit.fullExecution P :=
  (CircuitTheorems.commitments_and_zk h).fullCommitment.binding

example : FixedBit.FullPhysical P A :=
  (CircuitTheorems.commitments_and_zk h).fullCommitment.physical A

end OwfCommit.FullReadoutChecks
