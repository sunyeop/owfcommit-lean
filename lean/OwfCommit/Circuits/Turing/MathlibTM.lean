import OwfCommit.Circuits.Turing.MathlibTMSupport
import OwfCommit.Circuits.Turing.MathlibTMNetworks
import OwfCommit.Circuits.Inverters.Inverter

/-!
# Mathlib TM0 and the adaptive circuit model

* `external_iff_direct` states the ordinary function equivalence with
  `Turing.TM0`, `StateTransition.EvalsToInTime` and `ListBlank`.
* `exact_time` and `Back.run` give the individual compiler bounds.
  `supported_iff` permits Mathlib's finite support convention.
* `unary_iff`, `network_iff` and `selectors` apply to generation before
  the interactive data arrive. `public_disjoint` explains why the TM0
  right-tape convention cannot simply be used on unbounded suffixes
  with a clock depending only on a fixed public header.
* The applications below preserve the physical circuits, the false-only
  strategy restriction, the stopping laws and the retained channels.
-/
namespace OwfCommit.UniformTuringMachine

open ArgumentReduction ClassicalInteraction HamiltonianProtocol NativeSenderOpening
open CircuitModel (Network Strategy graphStrategy NandProver SameChannel)
open CircuitTMReverse (Word Uniform)
open CircuitInverter (Input Inverter Sized query)
open CircuitSimulatorMask (request)
open CircuitGates (Circuit)
open FiniteGateSet (Local)
open SharedOpeningProgram (Hardware Program)
open StackProgramUnary (ones)
open WordAlgorithmGrowth (Poly)
open InputSizedVerifier (native)
open LengthNormalization (Secure)
open ProtocolConstructionEndpoint (protocol)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 2600

theorem sized_iff (w : ℕ → ℕ) :
    Polynomial id ones (fun n => ones (w n)) ↔ Sized w := by
  rw [CircuitInverter.sized_iff,unary_iff]
  exact ⟨Uniform.computes,Uniform.of_computes⟩

/-- Controller on all valid gate addresses. The same total TM0 function
also has defined behaviour on every other word. -/
def Switches (q : ℕ → ℕ) (C : ∀ x : Input, Circuit (q x.1)) : Prop :=
  ∃ f, Polynomial List.length id f ∧
    ∀ x (k : Fin (C x).depth) (g : Local (q x.1)) (b : Bool),
      f (request (query x) k.val g b) = [(C x).enabled k g b]

theorem inverter (A : Inverter) :
    Polynomial id ones (fun n => ones (A.coins n)) ∧
    Polynomial id ones (fun n => ones (A.qubits n)) ∧
    Polynomial id ones (fun n => ones (A.sweeps n)) ∧ Switches A.qubits A.circuit := by
  obtain ⟨f,p,eq⟩ := A.controller
  exact ⟨(sized_iff _).mpr A.coins_uniform,(sized_iff _).mpr A.qubits_uniform,
    (sized_iff _).mpr A.sweeps_uniform,f,(nand_iff _).mpr p,eq⟩

theorem of_switches (coins qubits sweeps : ℕ → ℕ) (layout : UniformInverter.Readout)
    (C : ∀ x : Input, Circuit (qubits x.1)) (fixed : ∀ x, (C x).depth = sweeps x.1)
    (c : Polynomial id ones (fun n => ones (coins n)))
    (q : Polynomial id ones (fun n => ones (qubits n)))
    (s : Polynomial id ones (fun n => ones (sweeps n))) (control : Switches qubits C) :
    ∃ A : Inverter, A.coins = coins ∧ A.qubits = qubits ∧ A.sweeps = sweeps ∧
      A.layout = layout ∧ HEq A.circuit C ∧
      ∀ (d : ℕ → ℕ) n y, A.run d n y =
        (PMF.uniformOfFintype (Bits (coins n))).bind fun z =>
          (CircuitBorn.born (C (n,List.ofFn y ++ List.ofFn z))).map
            (layout.read n (qubits n)) := by
  obtain ⟨f,p,eq⟩ := control
  exact ⟨⟨coins,qubits,sweeps,layout,C,fixed,(sized_iff _).mp c,(sized_iff _).mp q,
    (sized_iff _).mp s,⟨f,p.nand,eq⟩⟩,rfl,rfl,rfl,rfl,HEq.rfl,fun _ _ _ => rfl⟩

theorem prover_iff {R : Relation} (S : Strategy R) :
    (∃ G B, Polynomial id ones (description G B) ∧
      ∃ h : (interface G B).FalseOnly R, (interface G B).strategy h = S) ↔
      ∃ M : Program R, graphStrategy R M = S := by
  rw [← NandProver.strategy_iff]
  constructor
  · rintro ⟨G,B,p,h,rfl⟩
    obtain ⟨N,rfl,rfl⟩ := (network_iff G B).mp p
    exact ⟨⟨N,h⟩,rfl⟩
  · rintro ⟨A,rfl⟩
    exact ⟨_,_,generated A.network,A.falseOnly,rfl⟩

theorem sender (P : BitProtocol) (rounds : Poly id P.rounds) {G B : PortLayout}
    (p : Polynomial id ones (description G B)) :
    ∃ M : Hardware, ∀ n (live : Transcript → Bool),
      let circuit := (interface G B).sender n
      let old := SenderMachine.interpreter.circuit P M n
      CircuitModel.BitPrefix.law circuit P n live = CircuitModel.BitPrefix.law old P n live ∧
      (∀ b, OpeningMixture.score (test circuit P n live) P n b =
        OpeningMixture.score (test old P n live) P n b) ∧
      (test circuit P n live).signedGap P n = (test old P n live).signedGap P n := by
  obtain ⟨N,rfl,rfl⟩ := (network_iff G B).mp p
  exact Network.lower P rounds N

def Equivalent (P : BitProtocol) (G B : PortLayout) (M : Hardware) : Prop :=
  ∀ n h (g : Graph h) (C : Cycle h) d i,
    SameChannel (SampledHonest.realRound CircuitAlphabet.programs
      (interface G B) P n h g C d i)
      (SampledHonest.realRound native M P n h g C d i)

theorem realize (P : BitProtocol) (M : Hardware) :
    ∃ G B, Polynomial id ones (description G B) ∧ Equivalent P G B M :=
  ⟨_,_,generated (Network.ofHardware M),Network.realize P M⟩

theorem verifier {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f) {G B : PortLayout}
    (p : Polynomial id ones (description G B)) :
    ∃ M : Hardware, Equivalent (protocol hf) G B M := by
  obtain ⟨N,rfl,rfl⟩ := (network_iff G B).mp p
  obtain ⟨select,correct⟩ := Network.compile hf
  exact ⟨select N,correct N⟩

theorem Equivalent.sequence {P : BitProtocol} {G B : PortLayout} {M : Hardware}
    (eq : Equivalent P G B M) (n h : ℕ) (g : Graph h) (C : Cycle h) (d : ℕ) :
    SameChannel (SequentialVerifier.sequence (List.ofFn (SampledHonest.realRound
      CircuitAlphabet.programs (interface G B) P n h g C d)))
      (SequentialVerifier.sequence (List.ofFn (SampledHonest.realRound native M P n h g C d))) :=
  SameChannel.sequence _ _ (eq n h g C d)

end
end OwfCommit.UniformTuringMachine
