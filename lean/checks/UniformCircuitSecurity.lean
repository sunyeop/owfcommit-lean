import OwfCommit.Circuits.UniformSecurity

/-!
# Uniform quantum circuits and inversion probabilities

The executable test compares an address-by-address simulation using
three CNOTs per pair to the interval specification. The proof tests
use the actual constructions, including the empty registers.
-/
namespace OwfCommit.UniformCircuitSecurityChecks

open CircuitExchange (act lo hi cx)
open CanonicalCircuit (Family OWF Hard Evaluated)
open FrontierCircuit (Device)
open UniformCircuitSecurity (Result security_from_uniform_circuits Argument)
open ProtocolConstructionEndpoint (protocol)
open UniformInverter (backend)
open WordAlgorithmGrowth (Poly)
open Cslib.Quantum (Circuit)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 920000

def swapProbe (p a b l : ℕ) (low : a+l ≤ b) (high : b+l ≤ p) (k : ℕ) : Bool :=
  let x : Bits p := fun i => k.testBit i.val
  let expected := act p a b l low high x
  let y := (List.finRange l).foldl (fun z j =>
    let i := lo p a b l low high j
    let t := hi p a b l low high j
    cx i t (cx t i (cx i t z))) x
  List.ofFn y == List.ofFn expected &&
    List.ofFn (act p a b l low high y) == List.ofFn x

def swaps : List Bool :=
  (List.range 8).flatMap fun p =>
    (List.range (p+1)).flatMap fun a =>
      (List.range (p+1)).flatMap fun b =>
        (List.range (p+1)).flatMap fun l =>
          if s : a+l ≤ b then
            if t : b+l ≤ p then (List.range (2^p)).map (swapProbe p a b l s t)
            else []
          else []

#guard swaps.length == 13739
#guard swaps.all id
#guard swapProbe 0 0 0 0 (by decide) (by decide) 0
#guard !(act 3 0 2 1 (by decide) (by decide) (fun i => i.val == 0) 0)
#guard act 3 0 2 1 (by decide) (by decide) (fun i => i.val == 0) 2

variable {d : ℕ → ℕ} {f : FunctionFamily d}

example (A : Family d) (n : ℕ) :
    Circuit.IsOver FrontierCircuit.alphabet (A.circuit n) := A.fixed n

example (A : Family d) :
    Poly id (fun n => A.width n + (A.circuit n).length) := A.polynomial

-- Two exchanges each way preserve the complete law, even for overlapping ports.
example (E : Evaluated f) (A : Family d) :
    (Family.ofFrontier (A.toFrontier E.width)).answers = A.answers := by
  rw [Family.ofFrontier_answers,A.toFrontier_answers]

example (E : Evaluated f) (A : Family d) (n : ℕ) :
    ((Family.ofFrontier (A.toFrontier E.width)).circuit n).length =
      (A.circuit n).length + 6*d n + 6*n := by
  rw [Family.ofFrontier_size,A.toFrontier_size]
  omega

example (E : Evaluated f) :
    Hard f ↔ IsPostQuantumOWF (FairTapeMachine.original backend d) f :=
  CanonicalCircuit.exact_iff E

example (h : OWF f) :
    PerfectlyCorrect (protocol h.secure) ∧
    StatisticallyHiding Device.execution (protocol h.secure) ∧
    CollapseBinding Device.execution (protocol h.secure) :=
  ⟨(security_from_uniform_circuits h).correct,(security_from_uniform_circuits h).statistical,(security_from_uniform_circuits h).binding⟩

example (h : OWF f) (A : Device) :
    Device.SenderCost (protocol h.secure) A ∧ UniformCircuitSecurity.Labels (protocol h.secure) A :=
  ⟨(security_from_uniform_circuits h).senders A,(security_from_uniform_circuits h).reversible A⟩

example (h : OWF f) : UniformCircuitSecurity.Replay (protocol h.secure) := (security_from_uniform_circuits h).replay

example (h : OWF f) (U : TranscriptBuffer.Processor)
    (R : ArgumentReduction.Relation) (r : MachineNP.IsNP R) :
    Argument h U R ∧ RetainedView.Argument h.secure R := by
  have a := UniformCircuitSecurity.from_np h U R r
  exact ⟨a,(UniformCircuitSecurity.argument_iff h U R).mp a⟩

example (h : OWF f) (R : ArgumentReduction.Relation) (r : MachineNP.IsNP R) :
    ∃ D : UniformDirectedCompiler.Compiler R,
      FrontierCircuit.Honest.Argument (protocol h.secure) D ∧
      (∀ A, Device.VerifierCost D (protocol h.secure) A) ∧
      (∀ B, Device.ProverCost D.toBinary.toReduction (protocol h.secure) B) := by
  obtain ⟨_,H⟩ := (security_from_uniform_circuits h).arguments
  obtain ⟨D,_,_,hon,_,v,p,_⟩ := H R r
  exact ⟨D,hon,v,p⟩

#check UniformCircuitSecurity.one_processor
#check FrontierCircuit.Honest.ArgumentCode.pathwise
#check FrontierCircuit.Honest.ArgumentCode.accepts
#check FrontierCircuit.Simulation.physical
#check FrontierCircuit.Control.joint
#check FrontierCircuit.Device.false_strategy_iff
#check FrontierCircuit.Device.Security.games
#check FrontierCircuit.Device.full_marginal
#check FrontierCircuit.Device.joint_views
#check FrontierCircuit.Strings.mean_square_iff
#check CircuitClassical.compile_xor
#check CircuitClassical.XorOracle.uncompute
#check CircuitLabel.Implementation.full_joint

end OwfCommit.UniformCircuitSecurityChecks
