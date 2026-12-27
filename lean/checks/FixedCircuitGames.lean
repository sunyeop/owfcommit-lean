import OwfCommit.CircuitTheorems

/-!
# One printed pair throughout the opening game and the proof
-/
namespace OwfCommit.FixedCircuitGamesChecks

open ArgumentReduction RelationExecution
open PrintedCircuit.Static.Window
open PrintedCircuit.Static (Panel Origin)
open SharedOpeningProgram (Hardware Program)
open CircuitModel (Strategy graphStrategy falseExperiment)
open CircuitFreshGraph.Prover (history)
open CanonicalCircuit (OWF)
open WordAlgorithmGrowth (Poly)
open ProtocolConstructionEndpoint (protocol)
open MachineNP (IsNP)
open NativeSenderOpening

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 440000
set_option maxRecDepth 3400

variable (P : BitProtocol) (p : Poly id P.rounds) (A : FixedBit) (M : Hardware)

example : ∃ B : FixedBit, B.first.data = PrintedCircuit.Static.Boot.data M ∧ B.later.Realizes M .bit ∧
    ∀ Q, SameOpening Q (SenderMachine.interpreter.circuit Q M) B.game := FixedBit.raise M

include p in
example : ∃ N : Hardware, SameOpening P A.game (SenderMachine.interpreter.circuit P N) :=
  A.lower P p

example (n : ℕ) (live : Transcript → Bool) :
    (test (A.game n) P n live).signedGap P n =
      (test (A.install.circuit n) P n live).signedGap P n :=
  (A.install_same P).gap n live

include p in
example : CollapseBinding FixedExecution.execution P ↔
    CollapseBinding FixedBit.execution P := FixedBit.binding_iff P p

example (F : Panel A.first.circuit) (G : Panel A.later.circuit) (n : ℕ)
    (s : A.Session P n) : A.charge F G P n s ≤ A.budget F G P n :=
  A.session F G P n s

variable {R : Relation} {K : ReductionModel} (D : WitnessPreservingReduction K R)
  (B : Station R) (N : Program R)

example : ∃ C : Station R, C.first.data = PrintedCircuit.Static.Boot.data N.toHardware ∧
    C.first.experiment = Origin.finite N.toHardware ∧
    C.later.Realizes N.toHardware .graph ∧ SameGames C.strategy (graphStrategy R N) :=
  Station.raise N

example : ∃ L : Program R, SameGames B.strategy (graphStrategy R L) := B.lower

example (T : Strategy R) :
    (∃ L : Program R, SameGames (graphStrategy R L) T) ↔
      ∃ C : Station R, SameGames C.strategy T := Station.histories T

example (g : SameGames B.strategy (graphStrategy R N)) (n k : ℕ) :
    history D P B.strategy n k = history D P (graphStrategy R N) n k := g.history_eq D P n k

example : B.first.FalseOnly R ↔ B.install.target.device.denote.FalseOnly R := B.supported

example : (∀ L : Program R, Negligible (fun n => falseExperiment D P (graphStrategy R L) n true)) ↔
    ∀ C : Station R, Negligible (fun n => (games R).experiment D P C n true) :=
  Station.sound_iff D P

variable {d : ℕ → ℕ} {f : FunctionFamily d} (h : OWF f)

example : CollapseBinding FixedBit.execution (protocol h.secure) :=
  (CircuitTheorems.commitments_and_zk h).reuse.binding

example : FixedBit.Physical (protocol h.secure) A :=
  (CircuitTheorems.commitments_and_zk h).reuse.physical A

example (r : IsNP R) :
    ∃ E : UniformDirectedCompiler.Compiler R, ∀ C : Station R,
      Negligible (fun n => (games R).experiment E.toBinary.toReduction (protocol h.secure) C n true) ∧
        ∃ (F : Panel C.first.circuit) (G : Panel C.later.circuit),
          C.Cost F G E.toBinary.toReduction (protocol h.secure) := by
  obtain ⟨_,_,_,a⟩ := (CircuitTheorems.commitments_and_zk h).arguments
  obtain ⟨E,b⟩ := a R r
  obtain ⟨_,_,z,_⟩ := b.reused
  exact ⟨E,fun C => ⟨z.games_secure.sound C,(z.physical C).2⟩⟩

end OwfCommit.FixedCircuitGamesChecks
