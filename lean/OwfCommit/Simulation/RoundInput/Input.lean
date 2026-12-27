import OwfCommit.Simulation.RoundInput.Dimension
import OwfCommit.Simulation.RejectedRounds.Session

/-! Read the public round at its actual input scale, including the logarithmic private dimension. Reject any retained register too wide for the verifier clock. -/
namespace OwfCommit.RoundInputCodeInput

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmFlush WordAlgorithmGrowth WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticTable (room lift source extended)
open GateArithmeticPacket (cat)
open UniformWordMachine (Machine Result)
open HonestImplementationBits (len width)
open PermutationIndexDivide (value value_append value_empty value_snoc)
open WordAlgorithmPredicate (Checks branch natEq natLt iteWord transfer)
open WordAlgorithmSum (numEq)
open NPRowCodec (encodeNat)
open GuessCircuitCost (Round)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

abbrev Run := Computes Round.size RoundInput.input

abbrev Term (f : Round → ℕ) := Run (digits f)

theorem roomFor : Fits Round.size RoundInput.input :=
  ((const _ 16).mul ((self Round.size).pow 2)).mono RoundInput.input_length_le

theorem fields :
    Run (fun J => RoundInputCodeBinary.repr J.n) ∧ Run (fun J => RoundInputCodeBinary.repr J.h) ∧
    Run (fun J => RoundInputCodeBinary.repr J.d) ∧ Run (fun J => RoundInputCodeBinary.repr J.i.val) ∧
    Run (fun J => RoundInput.adjacency J.graph) := by
  have W := identity Round.size RoundInput.input
  conv at W =>
    rhs
    ext J
    rw [RoundInput.input]
    simp only [RoundInputCodeBinary.encoded]
  obtain ⟨N,V⟩ := WordAlgorithmScan.project roomFor W
  obtain ⟨H,V⟩ := WordAlgorithmScan.project roomFor V
  obtain ⟨D,V⟩ := WordAlgorithmScan.project roomFor V
  obtain ⟨I,G⟩ := WordAlgorithmScan.project roomFor V
  exact ⟨N,H,D,I,G⟩

theorem parameter : Term Round.n :=
  RoundInputCodeBinary.number_of_repr roomFor fields.1
    ((self _).mono (by intro J; unfold Round.size SimulatorCost.size; omega))

theorem vertices : Term Round.h :=
  RoundInputCodeBinary.number_of_repr roomFor fields.2.1
    ((self _).mono (by intro J; unfold Round.size SimulatorCost.size; omega))

theorem position : Term (fun J => J.i.val) :=
  RoundInputCodeBinary.number_of_repr roomFor fields.2.2.2.1
    (((self _).pow 2).mono (fun J =>
      (J.i.isLt.le.trans (SequentialSoundness.logSquaredRounds_le J.n)).trans
        (Nat.pow_le_pow_left (by unfold Round.size SimulatorCost.size; omega) _)))

theorem qubits : Term (fun J => Nat.clog 2 J.d) :=
  RoundInputCodeDimension.precision roomFor fields.2.2.1

theorem rank : Term Round.size :=
  plus roomFor (plus roomFor (plus roomFor parameter vertices) qubits) (number roomFor 1)

theorem gate (A : AdaptiveVerifierProgram.Program) :
    Checks Round.size RoundInput.input (RejectedRoundSession.Supported A) := by
  have power := RoundInputCodeDimension.supported roomFor fields.2.2.1
  have K := WordAlgorithmMul.fuel roomFor rank A.gates.coefficient A.gates.degree
  have bound := natLt roomFor qubits (plus roomFor K (number roomFor 1))
  exact transfer (WordAlgorithmPredicate.and roomFor power bound)
    (fun _ => and_congr_right (fun _ => Nat.lt_succ_iff))

end OwfCommit.RoundInputCodeInput
