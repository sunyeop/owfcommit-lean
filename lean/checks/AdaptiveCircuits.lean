import OwfCommit.Circuits.UniformSecurity

/-! # Source programs, accepted tapes and checked applications -/
namespace OwfCommit.AdaptiveChecks

open FiniteGateSet (Raw RawStep stepOf)
open CircuitDefer (Program Descriptor)
open WordAlgorithmPair (pack)
open CircuitFeedforward (encode decode instruction trailing)
open CanonicalCircuit (describe portCheck OWF Family PrintedHard Evaluated)
open AdaptiveVerifier (branch)
open ProtocolConstructionEndpoint (protocol)
open UniformCircuitSecurity (Result security_from_uniform_circuits)
open FrontierCircuit (Device)
open WordAlgorithmGrowth (Poly)
open UniformInverter (backend)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 970000

def exampleOps : Program 2 2 := [
    .gates none [stepOf (.h 0)],
    .save 0 (.measure 0),
    .save 1 (.nand 0 0 (by decide) (by decide)),
    .gates (some 1) [stepOf (.x 1),stepOf (.t 1) true]]

def overwritten : Program 2 2 := [.save 0 (.measure 0),.save 0 (.measure 1)]

def single (q s : ℕ) (d : Descriptor) :=
  pack q (pack s (pack 1 (WordAlgorithmFields.fields (fun _ : Fin 1 => instruction d))))

#guard (decode (encode ([] : Program 0 0))).isSome
#guard (decode (encode exampleOps)).isSome
#guard (decode (encode overwritten)).isNone
#guard (decode (encode exampleOps ++ [false])).isNone
#guard (decode ((encode exampleOps).dropLast)).isNone
#guard (decode (single 1 2 ⟨false,false,1,0,0,[]⟩)).isSome
#guard (decode (single 1 2 ⟨false,false,2,0,0,[]⟩)).isNone
#guard (decode (single 1 2 ⟨false,false,1,1,0,[]⟩)).isNone
#guard (decode (single 0 2 ⟨false,true,0,0,1,[]⟩)).isNone
#guard (decode (single 0 2 ⟨false,true,1,0,0,[]⟩)).isSome
#guard (decode (single 1 2 ⟨true,true,2,0,0,[]⟩)).isNone
#guard (decode (single 1 2 ⟨true,false,0,0,0,[⟨.h 1,false⟩]⟩)).isNone
#guard branch exampleOps (fun j => j == 0) == 3
#guard branch exampleOps (fun j => j == 1) == 5

example {q s : ℕ} (a : Program q s) (b : Bool) (t : Message) :
    decode (encode a ++ b :: t) = none := trailing a b t

def gates (q : ℕ) : List Raw :=
  let as := List.range (q+1)
  as.flatMap fun i => [.h i,.t i,.x i] ++ as.flatMap fun j =>
    [.cnot i j] ++ as.map fun k => .toffoli i j k

def legal (q : ℕ) : Raw → Bool
  | .h i | .x i | .t i => decide (i < q)
  | .cnot i j => decide (i < q ∧ j < q ∧ i ≠ j)
  | .toffoli i j k => decide (i < q ∧ j < q ∧ k < q ∧ i ≠ j ∧ j ≠ k ∧ i ≠ k)

def packets : List (ℕ × RawStep) :=
  (List.range 5).flatMap fun q => (gates q).flatMap fun a => [(q,⟨a,true⟩),(q,⟨a,false⟩)]

def check (q : ℕ) (step : RawStep) :=
  let v := describe q [step]
  (CanonicalCircuit.decode v).isSome == legal q step.gate &&
    (CanonicalCircuit.decode (v ++ [true])).isNone &&
    (CanonicalCircuit.decode v.dropLast).isNone

#guard packets.length == 650
#guard (packets.filter (fun a => legal a.1 a.2.gate)).length == 160
#guard packets.all (fun a => check a.1 a.2)

def accept (q n d : ℕ) := portCheck (pack d (pack n (describe q [])))

#guard accept 0 0 0
#guard accept 2 2 2
#guard !accept 2 2 3
#guard !accept 2 3 2
#guard !portCheck (pack 1 (pack 1 []))

variable {d : ℕ → ℕ} {f : FunctionFamily d}

example (h : Evaluated f) :
    PrintedHard f ↔ IsPostQuantumOWF (FairTapeMachine.original backend d) f :=
  CanonicalCircuit.printed_exact h

example (h : Evaluated f) (hard : PrintedHard f) :
    ∃ a : OWF f, Result a := UniformCircuitSecurity.of_printers h hard

example (h : OWF f) :
    CollapseBinding AdaptiveSender.execution (protocol h.secure) ∧
      ∀ A, AdaptiveSender.Physical (protocol h.secure) A :=
  ⟨(security_from_uniform_circuits h).adaptiveBinding,(security_from_uniform_circuits h).adaptiveCost⟩

example (h : OWF f) :
    ∃ (B : FrontierCircuit.Control.Static d)
      (C : FrontierCircuit.Control.Static (CircuitOracle.controlWidth d)),
      CircuitOracle.Realizes f B ∧ CircuitOracle.Realizes (CircuitOracle.controlled f) C :=
  (security_from_uniform_circuits h).oracle

example (P : BitProtocol) (small : Poly id P.rounds) (A : AdaptiveSender.Family) :
    ∃ B : Device, AdaptiveSender.Matches P A B :=
  AdaptiveSender.compile P A small

example (A : Family d) (n : ℕ) (x : Bits (d n)) :
    CanonicalCircuit.execute (A.serialized n) n x = some (A.answers n x) :=
  A.execute_serialized n x

open ArgumentReduction RelationExecution

example {R : Relation} (A : CircuitAdaptiveSource.Prover R) :
    A.source.FalseOnly R ↔ A.device.denote.FalseOnly R := A.supported

example {R : Relation} {K : ReductionModel} (D : WitnessPreservingReduction K R)
    (P : BitProtocol) (A : CircuitAdaptiveSource.Prover R) :
    (CircuitAdaptiveSource.runs R).experiment D P A =
      (Device.runs R).experiment D P A.target := A.experiment D P

example {R : Relation} {K : ReductionModel} (D : WitnessPreservingReduction K R)
    (P : BitProtocol) (r : Poly id P.rounds) (A : CircuitAdaptiveGraph.Prover R) :
    (A.source.FalseOnly R ↔ A.target.device.denote.FalseOnly R) ∧
    (CircuitAdaptiveGraph.runs R).experiment D P A =
      (Device.runs R).experiment D P A.target ∧ A.Efficient D P :=
  ⟨A.supported,A.experiment D P,A.efficient D P r⟩

example (h : OWF f) (p : InverterLaw d) :
    (∃ A : FlaggedInverter.Flagged d, A.run = p) ↔
    ∃ B : FairTapeMachine.Code backend d, B.run = p :=
  (security_from_uniform_circuits h).laws p

example (eval : Evaluated f) (hard : FlaggedInverter.Hard f) :
    ∃ a : OWF f, Result a := UniformCircuitSecurity.of_flagged eval hard

example (h : OWF f) (n : ℕ) :
    ∀ A : FlaggedInverter.Flagged d,
      ((A.toFrontier h.1.width).circuit n).length =
        3*d n + (A.body.circuit n).length + 3*(n+1) :=
  fun A => A.toFrontier_size h.1.width n

example (h : OWF f) (R : Relation) (np : MachineNP.IsNP R) :
    ∃ (D : UniformDirectedCompiler.Compiler R)
      (S : SZKApproximateRepeats.RoundFamily InputSizedVerifier.native)
      (s : Device → SharedOpeningProgram.Hardware),
      ArgumentTheorem.ArgumentSecurity D.toBinary.toReduction
        (CircuitAdaptiveSource.runs R)
        (AdaptiveVerifier.views D.toBinary.toReduction S s)
        (protocol h.secure) ∧
      ArgumentTheorem.ArgumentSecurity D.toBinary.toReduction
        (CircuitAdaptiveGraph.runs R)
        (AdaptiveVerifier.views D.toBinary.toReduction S s)
        (protocol h.secure) ∧
      (∀ A : CircuitAdaptiveGraph.Prover R,
        A.Efficient D.toBinary.toReduction (protocol h.secure)) ∧
      (∀ A : AdaptiveVerifier.Family, A.Cost D (protocol h.secure)) := by
  obtain ⟨_,proof⟩ := (security_from_uniform_circuits h).arguments
  obtain ⟨D,_,_,_,_,_,_,s,_,_,_,_,a,_⟩ := proof R np
  exact ⟨D,_,s,a.measured,a.interactive,fun A => (a.interactions A).1,
    fun A => (a.verifiers A).1⟩

#check CanonicalCircuit.checked_bytes_iff
#check CircuitAdaptiveSource.Source.Installed.law
#check AdaptiveVerifier.Family.source_and_target
#check AdaptiveVerifier.Watch.full_event
#check AdaptiveVerifier.Watch.full_readout
#check AdaptiveSender.Family.Installed.same
#check AdaptiveSender.discard_joint
#check AdaptiveSender.binary_joint
#check CircuitOracle.Realizes.controlled_joint
#check CircuitOracle.Realizes.twice_joint
#check TranscriptBridge.Terminal.adaptive_full
#check TranscriptBridge.Terminal.adaptive_channel
#check TranscriptBridge.Terminal.exists_common_writer_and_reader

end OwfCommit.AdaptiveChecks
