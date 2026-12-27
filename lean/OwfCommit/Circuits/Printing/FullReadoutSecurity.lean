import OwfCommit.Circuits.Printing.FixedSecurity
import OwfCommit.Circuits.Printing.FullReadoutPlays
import OwfCommit.Circuits.Printing.FullReadoutBit
import OwfCommit.Circuits.Printing.FullReadoutProverCost

/-!
# Security with a separate measurement record

The sender and prover can inspect every measured bit even when the public
input fills its port. The constructed protocol has polynomially bounded
replies on all inputs. In the soundness direction the finite implementation
may depend on the chosen reduction. The verifier view and simulator are fixed
during the transfer.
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
The sender models agree on opening experiments for `P`. For each fixed
reduction, the prover models agree on the joint initialization and all
prefixes of the graph experiment. These correspondences yield equivalence
of the respective binding and soundness statements.
-/
structure FullAgreement : Prop where
  rounds : Poly id P.rounds
  replies : ∃ U, Poly id U ∧ Responses P U
  sender : ∀ M : Hardware, ∃ A : FixedBit, A.first.data = Boot.data M ∧
    ∀ Q, SameOpening Q (SenderMachine.interpreter.circuit Q M) A.full
  finite : ∀ A : FixedBit, ∃ M : Hardware,
    SameOpening P A.full (SenderMachine.interpreter.circuit P M)
  openings : ∀ T, (∃ M : Hardware, SameOpening P (SenderMachine.interpreter.circuit P M) T) ↔
    ∃ A : FixedBit, SameOpening P A.full T
  binding : CollapseBinding FixedExecution.execution P ↔ CollapseBinding FixedBit.fullExecution P
  prover : ∀ R (M : Program R), ∃ A : Station R, A.first.data = Boot.data M.toHardware ∧
    A.first.experiment = Origin.finite M.toHardware ∧ SameGames A.full (graphStrategy R M)
  original : ∀ R {K : ReductionModel} (D : WitnessPreservingReduction K R) (A : Station R),
    ∃ M : Program R, SamePlay D P A.full (graphStrategy R M)
  histories : ∀ R {K : ReductionModel} (D : WitnessPreservingReduction K R) (T : Strategy R),
    (∃ M : Program R, SamePlay D P (graphStrategy R M) T) ↔ ∃ A : Station R, SamePlay D P A.full T
  sound : ∀ R {K : ReductionModel} (D : WitnessPreservingReduction K R),
    (∀ M : Program R, Negligible (fun n => falseExperiment D P (graphStrategy R M) n true)) ↔
    ∀ A : Station R, Negligible (fun n => (fullGames R).experiment D P A n true)

theorem full_agreement (p : Poly id P.rounds) {U : ℕ → ℕ} (u : Poly id U) (r : Responses P U) :
    FullAgreement P :=
  ⟨p,⟨U,u,r⟩,FixedBit.full_reader_of_finite,fun A => A.finite_of_full_reader P p u r,
    FixedBit.full_class_iff P p u r,FixedBit.full_binding_iff P p u r,
    fun _ => Station.full_reader_of_finite,fun _ {_} D A => A.finite_of_full_reader D P p u r,
    fun _ {_} D => Station.full_histories D P p u r,
    fun _ {_} D => Station.full_sound_iff D P p u r⟩

/--
Derive the round and reply bounds and both simulations for the protocol
constructed from `hf`.
-/
theorem full_protocol {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f) :
    FullAgreement (protocol hf) := by
  obtain ⟨_,u,r⟩ := responses hf
  exact full_agreement _ (StringCommitment.length_poly (StringCommitment.public_protocol hf).rounds) u r

namespace FixedBit
variable (A : FixedBit)

/--
Resource bounds for direct execution and for a generated device with a
reversible opening test. Its signed gap agrees for every stopping
predicate and is negligible in absolute value when all branches are live.
-/
structure FullPhysical : Prop where
  direct : ∃ (F : Panel A.first.circuit) (G : Panel A.later.circuit), A.FullCost F G P
  coherent : ∃ T : FrontierCircuit.Device, SameOpening P A.full T.denote.sender ∧
    FrontierCircuit.Device.SenderCost P T ∧
    ∃ L : CircuitLabel.Implementation T, Polynomial id ones L.layout ∧ L.Budget P ∧
      (∀ n live, L.gap P n live = (test (A.full n) P n live).signedGap P n) ∧
      Negligible (fun n => ENNReal.ofReal |L.gap P n (fun _ => true)|)

theorem fullPhysical {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f) :
    FullPhysical (protocol hf) A := by
  have p := StringCommitment.length_poly (StringCommitment.public_protocol hf).rounds
  obtain ⟨_,u,r⟩ := responses hf
  obtain ⟨F⟩ := Family.panel A.first.uniform
  obtain ⟨G⟩ := Family.panel A.later.uniform
  obtain ⟨_,_,_,T,_,g⟩ := A.widen _ p u r
  obtain ⟨D,h,s,L,q,b,a,t⟩ := (A.replace T).physical hf |>.coherent
  exact ⟨⟨F,G,A.fullCost F G _ p⟩,D,g.trans h,s,L,q,b,
    fun n live => (a n live).trans (g.gap n live).symm,t⟩

end FixedBit

/--
Commitment correctness, hiding, collapse binding and physical resource
bounds when the sender may read the entire measurement.
-/
structure FullCommitment : Prop where
  efficient : FixedBit.fullExecution.uniformClassicalP P
  correct : PerfectlyCorrect P
  statistical : StatisticallyHiding FixedBit.fullExecution P
  binding : CollapseBinding FixedBit.fullExecution P
  physical : ∀ A : FixedBit, FixedBit.FullPhysical P A

theorem full_commitment {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f) :
    FullCommitment (protocol hf) := by
  have h := FixedExecution.commitment hf
  exact ⟨h.1,h.2.1,h.2.2.1,(full_protocol hf).binding.mp (FixedExecution.collapse_binding hf),
    fun A => A.fullPhysical hf⟩

variable {R : Relation} {K : ReductionModel} (D : WitnessPreservingReduction K R)
    (S : RoundFamily native) (s : FrontierCircuit.Device → Hardware)

/--
Argument security and prover costs with full readout. The source and the
installed device satisfy the same false-statement condition.
-/
structure FullArgument : Prop where
  games_secure : ArgumentSecurity D (fullGames R) (views D S s) P
  physical : ∀ A : Station R, (A.first.FalseOnly R ↔ A.install.target.device.denote.FalseOnly R) ∧
    ∃ (B : Panel A.first.circuit) (G : Panel A.later.circuit), A.FullCost B G D P

/--
Change only the prover's readout convention, keeping the reduction,
verifier views and simulator selection fixed.
-/
theorem full_argument (a : FullAgreement P) (old : Argument P D S s) :
    FullArgument P D S s := by
  have finite := (Station.sound_iff D P).mpr old.games_secure.sound
  refine ⟨⟨old.games_secure.complete,(a.sound R D).mp finite,old.games_secure.zeroKnowledge⟩,?_⟩
  intro A
  obtain ⟨B⟩ := Family.panel A.first.uniform
  obtain ⟨G⟩ := Family.panel A.later.uniform
  exact ⟨A.supported,B,G,A.fullCost B G D P a.rounds⟩

end
end OwfCommit.PrintedCircuit.Static.Window
