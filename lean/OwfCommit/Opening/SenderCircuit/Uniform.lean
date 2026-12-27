import OwfCommit.Opening.SenderCircuit.Plan
import OwfCommit.Opening.SenderCircuit.Observer

/-! Uniform generation of the scheduled sender, including the report
on arbitrary history words and all allocation and output bounds. -/
namespace OwfCommit.SenderCircuitUniform

open ClassicalInteraction
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin
open WordAlgorithmTrace (record)
open WordAlgorithmSlice (take)
open WordAlgorithmBit (uniformBits)
open WordAlgorithmMul (fuel)
open GateArithmeticPacket (cat)
open VerifierInputList (Commands)
open VerifierInputLoad (gatesOf)
open RoundSchedulePlan (bytes)
open SenderMachine (Program observer width)
open SenderCircuitObserver (encode result serialize)
open VerifierInputReport (decode)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n j k : X → ℕ} {u c : X → Word} {t : X → Transcript}

theorem sizes (A : Program) (input : Fits r u) (N : Computes r u (digits n)) :
    Computes r u (digits fun x => width A (n x)) ∧
    Computes r u (digits fun x => A.gates.fuel (n x)) ∧
    Computes r u (digits fun x => (observer A).fuel (n x)) ∧
    Computes r u (digits fun _ => 1) :=
  ⟨(SenderCircuitCode.initial A input N).1,
    fuel input N A.gates.coefficient A.gates.degree,
    fuel input N (observer A).coefficient (observer A).degree,number input 1⟩

theorem first (h : ∀ x, List (Bits (k x))) (input : Fits r u) (K : Computes r u (digits k))
    (H : Computes r u (fun x => bytes (h x))) :
    Computes r u (fun x => List.ofFn ((h x).headD (fun _ => false))) :=
  (take input (cat input H (uniformBits input K false)) K).output
    (fun x => ProverInitializationTape.bytes_head (h x))

theorem initial (A : Program) (h : ∀ x, List (Bits (k x)))
    (input : Fits r u) (N : Computes r u (digits n)) :
    Commands r u (fun x => gatesOf ((SenderCircuitPlan.initial A (n x) (k x)).word (h x))) :=
  (SenderCircuitCode.initial A input N).2.2

theorem prepare (A : Program) (h : ∀ x, List (Bits (k x)))
    (input : Fits r u) (N : Computes r u (digits n))
    (T : Computes r u (fun x => record (t x))) (C : Computes r u c) :
    Commands r u (fun x =>
      gatesOf ((SenderCircuitPlan.prepare A (n x) (k x) (t x) (c x)).word (h x))) :=
  (SenderCircuitCode.prepare A input N T C).2.1

theorem send (A : Program) (h : ∀ x, List (Bits (k x))) (input : Fits r u)
    (N : Computes r u (digits n)) (K : Computes r u (digits k)) (J : Computes r u (digits j))
    (T : Computes r u (fun x => record (t x))) (C : Computes r u c)
    (H : Computes r u (fun x => bytes (h x))) :
    let P := fun x => SenderCircuitPlan.send A (n x) (k x) (j x) (t x) (c x)
    Commands r u (fun x => gatesOf ((P x).word (h x))) ∧
    Computes r u (fun x => encode ((P x).output (h x))) := by
  have D := SenderCircuitCode.send A input N J T C
  have R := result A (fun x => (h x).headD (fun _ => false)) input N D (first h input K H)
  exact ⟨D.2.1,serialize input (decode input R)⟩

theorem read (A : Program) (h : ∀ x, List (Bits (k x))) (input : Fits r u)
    (N : Computes r u (digits n)) (K : Computes r u (digits k))
    (T : Computes r u (fun x => record (t x))) (C : Computes r u c)
    (H : Computes r u (fun x => bytes (h x))) :
    let P := fun x => SenderCircuitPlan.read A (n x) (k x) (t x) (c x)
    Commands r u (fun x => gatesOf ((P x).word (h x))) ∧
    Computes r u (fun x => [(P x).output (h x)]) :=
  ⟨(SenderCircuitCode.read A input N T C).2.1,
    SenderCircuitObserver.read A (fun x => (h x).headD (fun _ => false))
      input N T C (first h input K H)⟩

end
end OwfCommit.SenderCircuitUniform
