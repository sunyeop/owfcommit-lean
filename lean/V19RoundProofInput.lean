import V19RoundProofDimension
import V19RejectProofSession

/-! Read the public round at its actual input scale, including the logarithmic private dimension. Reject any retained register too wide for the verifier clock. -/
namespace OwfCommit.V19RoundProofInput

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofFlush V19RoutineProofGrowth V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofTable (room lift source extended)
open V19CircuitProofPacket (cat)
open V19UniformWordMachine (Machine Result)
open V19HonestProofBits (len width)
open V19RankProofDivide (value value_append value_empty value_snoc)
open V19RoutineProofPredicate (Checks branch natEq natLt iteWord transfer)
open V19RoutineProofSum (numEq)
open V19NPRowCodec (encodeNat)
open GuessCircuitCost (Round)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

abbrev Run := Computes Round.size V19RoundInput.input

abbrev Term (f : Round → ℕ) := Run (digits f)

theorem roomFor : Fits Round.size V19RoundInput.input :=
  ((const _ 16).mul ((self Round.size).pow 2)).mono V19RoundInput.input_length_le

theorem fields :
    Run (fun J => V19RoundProofBinary.repr J.n) ∧ Run (fun J => V19RoundProofBinary.repr J.h) ∧
    Run (fun J => V19RoundProofBinary.repr J.d) ∧ Run (fun J => V19RoundProofBinary.repr J.i.val) ∧
    Run (fun J => V19RoundInput.adjacency J.graph) := by
  have W := identity Round.size V19RoundInput.input
  conv at W =>
    rhs
    ext J
    rw [V19RoundInput.input]
    simp only [V19RoundProofBinary.encoded]
  obtain ⟨N,V⟩ := V19RoutineProofScan.project roomFor W
  obtain ⟨H,V⟩ := V19RoutineProofScan.project roomFor V
  obtain ⟨D,V⟩ := V19RoutineProofScan.project roomFor V
  obtain ⟨I,G⟩ := V19RoutineProofScan.project roomFor V
  exact ⟨N,H,D,I,G⟩

theorem parameter : Term Round.n :=
  V19RoundProofBinary.number_of_repr roomFor fields.1
    ((self _).mono (by intro J; unfold Round.size SimulatorCost.size; omega))

theorem vertices : Term Round.h :=
  V19RoundProofBinary.number_of_repr roomFor fields.2.1
    ((self _).mono (by intro J; unfold Round.size SimulatorCost.size; omega))

theorem position : Term (fun J => J.i.val) :=
  V19RoundProofBinary.number_of_repr roomFor fields.2.2.2.1
    (((self _).pow 2).mono (fun J =>
      (J.i.isLt.le.trans (SequentialSoundness.logSquaredRounds_le J.n)).trans
        (Nat.pow_le_pow_left (by unfold Round.size SimulatorCost.size; omega) _)))

theorem qubits : Term (fun J => Nat.clog 2 J.d) :=
  V19RoundProofDimension.precision roomFor fields.2.2.1

theorem rank : Term Round.size :=
  plus roomFor (plus roomFor (plus roomFor parameter vertices) qubits) (number roomFor 1)

theorem gate (A : V19AdaptiveVerifierProgram.Program) :
    Checks Round.size V19RoundInput.input (V19RejectProofSession.Supported A) := by
  have power := V19RoundProofDimension.supported roomFor fields.2.2.1
  have K := V19RoutineProofMul.fuel roomFor rank A.gates.coefficient A.gates.degree
  have bound := natLt roomFor qubits (plus roomFor K (number roomFor 1))
  exact transfer (V19RoutineProofPredicate.and roomFor power bound)
    (fun _ => and_congr_right (fun _ => Nat.lt_succ_iff))

end OwfCommit.V19RoundProofInput
