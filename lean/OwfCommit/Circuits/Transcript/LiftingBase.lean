import OwfCommit.Circuits.Transcript.GraphViews
import OwfCommit.Circuits.Adaptive.Views
import OwfCommit.Transcripts.Simulation.Source

/-!
# A register for the transcript in the graph input

A public statement register and a classical transcript register are
attached to the verifier's private memory. The reference stays untouched.
When the enlarged private dimension is a power of two, the canonical
inclusion is unitary. Its inverse is an ordinary private output channel.
-/

namespace OwfCommit.TranscriptCircuit

open ClassicalInteraction OutputChannel Matrix
open VerifierSimulation (TrueInput)
open TranscriptBridge (attach attach_pos attach_trace)
open CircuitSimulatorTrace (wires pad_gram embed)
open CircuitSimulator (isometry)
open CompiledViews (withReference)
open scoped Kronecker
open private OwfCommit.CompiledViews.flatten_conjugate from OwfCommit.Simulation.CompiledViews

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

def widened (X : TrueInput) {M : ℕ} (a : Fin M) : TrueInput where
  vertices := X.vertices
  graph := X.graph
  witness := X.witness
  validCycle := X.validCycle
  containsCycle := X.containsCycle
  privateDim := X.privateDim * M
  referenceDim := X.referenceDim
  initial := attach a X.initial
  initial_pos := attach_pos a X.initial_pos
  initial_trace := (attach_trace a X.initial).trans X.initial_trace

theorem fit_statement (x : Message) {d M : ℕ} (hd : 2^Nat.clog 2 d = d)
    (hm : 2^Nat.clog 2 M = M) :
    2^Nat.clog 2 ((d * StatementRegister.width x) * M) =
      (d * StatementRegister.width x) * M := by
  have e : (d * StatementRegister.width x) * M =
      2 ^ (Nat.clog 2 d + (2*x.length+1) + Nat.clog 2 M) := by
    rw [pow_add,pow_add,hd,hm,StatementRegister.width_eq_pow]
  rw [e,Nat.clog_pow _ _ Nat.one_lt_two]

private theorem reverse_gram {d e : ℕ} (T : RewindCircuit.Rect d e) (fit : e = d)
    (h : Tᴴ * T = 1) : (Tᴴ)ᴴ * Tᴴ = 1 := by
  subst e
  rw [Matrix.conjTranspose_conjTranspose]
  exact mul_eq_one_comm.mp h

variable {d r : ℕ}

def unpad (fit : 2^wires d = d) : Channel (2^wires d) d :=
  isometry (CircuitSimulatorTrace.pad d)ᴴ (reverse_gram _ fit (pad_gram d))

theorem unpad_apply (fit : 2^wires d = d) (σ : JointOperator (2^wires d) r) :
    (withReference (unpad fit) r).apply (jointToOperator σ) =
      let T := (CircuitSimulatorTrace.pad d)ᴴ ⊗ₖ (1 : Operator r)
      jointToOperator (T * σ * Tᴴ) := by
  simp only [Channel.apply,withReference,unpad,isometry,Fintype.sum_unique]
  exact (OwfCommit.CompiledViews.flatten_conjugate (CircuitSimulatorTrace.pad d)ᴴ σ).symm

theorem unpad_embed (fit : 2^wires d = d) (ρ : JointOperator d r) :
    (withReference (unpad fit) r).apply (jointToOperator (embed ρ)) = jointToOperator ρ := by
  let T := CircuitSimulatorTrace.pad d ⊗ₖ (1 : Operator r)
  have gram : Tᴴ * T = 1 := by
    rw [show T = _ from rfl,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul,pad_gram,Matrix.one_mul,Matrix.one_kronecker_one]
  have inv : (CircuitSimulatorTrace.pad d)ᴴ ⊗ₖ (1 : Operator r) = Tᴴ := by
    rw [show T = _ from rfl,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]
  rw [unpad_apply]
  dsimp only
  rw [inv,Matrix.conjTranspose_conjTranspose]
  change jointToOperator (Tᴴ * (T * ρ * Tᴴ) * T) = _
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,gram,Matrix.one_mul,
    Matrix.mul_assoc,gram,Matrix.mul_one]

end
end OwfCommit.TranscriptCircuit
