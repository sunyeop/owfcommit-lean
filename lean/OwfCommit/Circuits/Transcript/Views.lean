import OwfCommit.Circuits.Transcript.Schedule
import OwfCommit.Circuits.Transcript.ClockSlots
import OwfCommit.Circuits.Transcript.LiftingChannel
import OwfCommit.Circuits.Transcript.ReplaySimulated

/-!
# Logged views at the statement interface

The simulation consists of the public reduction, a private channel on
an enlarged register, a basis measurement of the bank and one uniform
classical decoder. Neither the simulator circuit nor the decoder takes a
true witness. Input qubits may be entangled with an arbitrary reference.
-/
namespace OwfCommit.TranscriptCircuit

open ArgumentReduction ClassicalInteraction RelationExecution OutputChannel
open FrontierCircuit (Device)
open CircuitSimulator (Algorithm)
open TranscriptBridge (attach lifted returned sourceReal Update feed sector Event)
open TranscriptBuffer (Processor)
open CompiledViews (withReference)
open StatementRegister (width)
open scoped ENNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 700000
set_option maxRecDepth 3100

structure Recorder where
  verifier : Device
  coefficient : ℕ
  degree : ℕ

namespace Recorder

variable {K R} (D : WitnessPreservingReduction K R) (T : Recorder) (A : Subject)
  (P : BitProtocol) (B : Algorithm) (n : ℕ) (X : TrueSample R)
  (hd : 2^Nat.clog 2 X.privateDim = X.privateDim)

def Correct : Prop := Captures P A T.verifier T.coefficient T.degree

def room (n : ℕ) (x : Message) (d : ℕ) :=
  capacity T.coefficient T.degree (originalSize D n x d)

def bank (n : ℕ) (x : Message) (d : ℕ) := slots (room D T n x d) n

def labels (n : ℕ) (x : Message) (d : ℕ) :=
  2^extent D T.coefficient T.degree n x d

theorem fit (n : ℕ) (x : Message) (d : ℕ) (power : 2^Nat.clog 2 d = d) :
    2^Nat.clog 2 ((d * width x)*labels D T n x d) = (d * width x)*labels D T n x d := by
  apply fit_statement x power
  rw [labels,Nat.clog_pow _ _ Nat.one_lt_two]

theorem statement_dim (x : Message) {d : ℕ} (power : 2^Nat.clog 2 d = d) :
    2^Nat.clog 2 (d * width x) = d * width x := by
  have e : d * width x = 2^(Nat.clog 2 d + (2*x.length+1)) := by
    rw [pow_add,power,StatementRegister.width_eq_pow]
  rw [e,Nat.clog_pow _ _ Nat.one_lt_two]

local notation "s" => bank D T n X.statement X.privateDim
local notation "Y" => lifted D A.system A.verifier n X
local notation "σ₀" => (graphReal P T.verifier n (widened Y (s).blank)).branch () (attach (s).blank (Y).initial)

def realState : JointOperator (X.privateDim * labels D T n X.statement X.privateDim) X.referenceDim :=
  returned (d := X.privateDim) (w := width X.statement) σ₀

def views (hd : 2^Nat.clog 2 X.privateDim = X.privateDim) : ReceiverViews :=
  returnedViews D A T.verifier P B n X (s).blank (fit D T n X.statement X.privateDim hd)

def simulate (n : ℕ) (x : Message) (d : ℕ) (power : 2^Nat.clog 2 d = d) :
    Channel d (d * labels D T n x d) :=
  privateSimulator D B n x d (bank D T n x d).blank (fit D T n x d power)

include hd

theorem real :
    (views D T A P B n X hd).state false = jointToOperator (realState D T A P n X) :=
  returned_real ..

theorem simulated :
    (views D T A P B n X hd).state true =
      (withReference (simulate D T B n X.statement X.privateDim hd) X.referenceDim).apply
        (jointToOperator X.initial) :=
  (execute_channel D B n X.statement X.privateDim (s).blank (fit D T n X.statement X.privateDim hd)
    X.referenceDim X.initial).symm

variable (H : Processor) (matchT : Correct T A P)

include matchT

theorem recorded :
    Replay.Recorded A s H Y P σ₀ :=
  matchT H n Y (statement_dim _ hd)

theorem readout :
    ∀ c, sector c c (realState D T A P n X) ≠ 0 → (s).Readout H c :=
  Replay.returned_readout s H (d := X.privateDim) (w := width X.statement) (σ := σ₀)
    (recorded D T A P n X hd H matchT).valid

theorem failure :
    ENNReal.ofReal (readoutFailure D s H B X (fit D T n X.statement X.privateDim hd)) ≤
      (views D T A P B n X hd).traceDistance :=
  readoutFailure_le D s H A T.verifier P B X _ (recorded D T A P n X hd H matchT)

theorem replay (L : SlotsDecoder H) {m : ℕ} (δ : Update m) (a : Fin m) :
    sourceReal D A.system A.verifier P n X δ a =
      ∑ c, attach (feed δ a (L.read n (room D T n X.statement X.privateDim) c))
        (sector c c (realState D T A P n X)) := by
  simp only [SlotsDecoder.read_eq]
  exact Replay.source s H D A.system A.verifier P X σ₀
    (recorded D T A P n X hd H matchT).replay δ a

end Recorder
end
end OwfCommit.TranscriptCircuit
