import OwfCommit.Circuits.Printing.FixedBitCost
import OwfCommit.Circuits.Printing.BitSupport
import OwfCommit.Circuits.Printing.SameGames
import OwfCommit.Circuits.Printing.StationCost
import OwfCommit.Circuits.Printing.Games

/-!
# Security with one initialization circuit and one continuation circuit

The continuation circuit acts on the private register left by the
initialization. Its reader sees a blank measurement field when the public
input fills the inspection window. The opening test computes a coherent label
from a basis index.
-/
namespace OwfCommit.PrintedCircuit.Static.Window

open ArgumentReduction RelationExecution
open CircuitModel (Strategy graphStrategy falseExperiment)
open SharedOpeningProgram (Hardware Program)
open WordAlgorithmGrowth (Poly)
open ProtocolConstructionEndpoint (protocol)
open LengthNormalization (Secure)
open UniformTuringMachine (Polynomial)
open StackProgramUnary (ones)
open SZKApproximateRepeats (RoundFamily)
open InputSizedVerifier (native)
open ArgumentTheorem (ArgumentSecurity)
open NativeSenderOpening
open scoped ENNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 520000
set_option maxRecDepth 3200

variable (P : BitProtocol)

/--
The finite and reusable-circuit descriptions give the same sender opening
experiments for `P` and the same prover histories for all reductions and
protocols. Binding and soundness transfer both ways.
-/
structure Agreement : Prop where
  sender : ∀ M : Hardware, ∃ A : FixedBit, A.first.data = Boot.data M ∧
    A.later.Realizes M .bit ∧ ∀ Q, SameOpening Q (SenderMachine.interpreter.circuit Q M) A.game
  finite : ∀ A : FixedBit, ∃ M : Hardware,
    SameOpening P A.game (SenderMachine.interpreter.circuit P M)
  openings : ∀ T, (∃ M : Hardware, SameOpening P (SenderMachine.interpreter.circuit P M) T) ↔
    ∃ A : FixedBit, SameOpening P A.game T
  binding : CollapseBinding FixedExecution.execution P ↔ CollapseBinding FixedBit.execution P
  prover : ∀ R (M : Program R), ∃ A : Station R, A.first.data = Boot.data M.toHardware ∧
    A.first.experiment = Origin.finite M.toHardware ∧ A.later.Realizes M.toHardware .graph ∧
    SameGames A.strategy (graphStrategy R M)
  original : ∀ R (A : Station R), ∃ M : Program R, SameGames A.strategy (graphStrategy R M)
  histories : ∀ R (T : Strategy R), (∃ M : Program R, SameGames (graphStrategy R M) T) ↔
    ∃ A : Station R, SameGames A.strategy T
  sound : ∀ R {K : ReductionModel} (D : WitnessPreservingReduction K R) (Q : BitProtocol),
    (∀ M : Program R, Negligible (fun n => falseExperiment D Q (graphStrategy R M) n true)) ↔
    ∀ A : Station R, Negligible (fun n => (games R).experiment D Q A n true)

theorem agreement (p : Poly id P.rounds) : Agreement P :=
  ⟨FixedBit.raise,fun A => A.lower P p,FixedBit.class_iff P p,FixedBit.binding_iff P p,
    fun _ => Station.raise,fun _ => Station.lower,fun _ => Station.histories,
    fun _ {_} D Q => Station.sound_iff D Q⟩

namespace FixedBit
variable (A : FixedBit)

structure Physical : Prop where
  direct : ∃ (F : Panel A.first.circuit) (G : Panel A.later.circuit), A.Cost F G P
  coherent : ∃ T : FrontierCircuit.Device, SameOpening P A.game T.denote.sender ∧
    FrontierCircuit.Device.SenderCost P T ∧
    ∃ L : CircuitLabel.Implementation T, Polynomial id ones L.layout ∧ L.Budget P ∧
      (∀ n live, L.gap P n live = (test (A.game n) P n live).signedGap P n) ∧
      Negligible (fun n => ENNReal.ofReal |L.gap P n (fun _ => true)|)

theorem physical {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f) :
    Physical (protocol hf) A := by
  have p := StringCommitment.length_poly (StringCommitment.public_protocol hf).rounds
  obtain ⟨F⟩ := Family.panel A.first.uniform
  obtain ⟨G⟩ := Family.panel A.later.uniform
  obtain ⟨T,h⟩ := A.device (protocol hf) p
  obtain ⟨L,q,b,g,t⟩ := CircuitLabel.security hf T
  exact ⟨⟨F,G,A.cost F G _ p⟩,T,h,FrontierCircuit.Device.sender_cost hf T,L,q,b,
    fun n live => (g n live).trans (h.gap n live).symm,t⟩

end FixedBit

/--
Commitment security with the bounded reader, including cost bounds for the
sender and its coherent opening test.
-/
structure Commitment : Prop where
  efficient : FixedBit.execution.uniformClassicalP P
  correct : PerfectlyCorrect P
  statistical : StatisticallyHiding FixedBit.execution P
  binding : CollapseBinding FixedBit.execution P
  physical : ∀ A : FixedBit, FixedBit.Physical P A

theorem commitment {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f) :
    Commitment (protocol hf) := by
  have p := StringCommitment.length_poly (StringCommitment.public_protocol hf).rounds
  have h := FixedExecution.commitment hf
  exact ⟨h.1,h.2.1,h.2.2.1,(FixedBit.binding_iff _ p).mp (FixedExecution.collapse_binding hf),
    fun A => A.physical hf⟩

variable {R : Relation} {K : ReductionModel} (D : WitnessPreservingReduction K R)
    (S : RoundFamily native) (s : FrontierCircuit.Device → Hardware)

/--
Argument security for reusable prover circuits. Installation preserves the
false-statement condition, and the costs cover both initialization and the
interactive prover.
-/
structure Argument : Prop where
  games_secure : ArgumentSecurity D (games R) (views D S s) P
  physical : ∀ A : Station R, (A.first.FalseOnly R ↔ A.install.target.device.denote.FalseOnly R) ∧
    ∃ (B : Panel A.first.circuit) (G : Panel A.later.circuit), A.Cost B G D P

/--
Translate the adaptive argument while retaining its verifier views and
simulator selection.
-/
theorem argument (p : Poly id P.rounds) (old : FreshAncilla.Security D S s P) :
    Argument P D S s := by
  refine ⟨⟨old.games.complete,?_,fun V => ⟨select s V,secure_with D S s P old V⟩⟩,?_⟩
  · intro A
    change Station R at A
    rw [A.experiment D P,A.install.experiment D P]
    exact old.games.sound A.install.target
  · intro A
    obtain ⟨B⟩ := Family.panel A.first.uniform
    obtain ⟨G⟩ := Family.panel A.later.uniform
    exact ⟨A.supported,B,G,A.cost B G D P p⟩

end
end OwfCommit.PrintedCircuit.Static.Window
