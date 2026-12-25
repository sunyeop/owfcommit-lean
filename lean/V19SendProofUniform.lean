import V19SendProofPlan
import V19SendProofObserver

/-! Uniform generation of the scheduled sender, including the report
on arbitrary history words and all allocation and output bounds. -/
namespace OwfCommit.V19SendProofUniform

open ClassicalInteraction
open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofJoin
open V19RoutineProofTrace (record)
open V19RoutineProofSlice (take)
open V19RoutineProofBit (uniformBits)
open V19RoutineProofMul (fuel)
open V19CircuitProofPacket (cat)
open V19DecodeProofList (Commands)
open V19DecodeProofLoad (gatesOf)
open V19ScheduleProofPlan (bytes)
open V19UniformSender (Program observer width)
open V19SendProofObserver (encode result serialize)
open V19DecodeProofReport (decode)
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
  ⟨(V19SendProofCode.initial A input N).1,
    fuel input N A.gates.coefficient A.gates.degree,
    fuel input N (observer A).coefficient (observer A).degree,number input 1⟩

theorem first (h : ∀ x, List (Bits (k x))) (input : Fits r u) (K : Computes r u (digits k))
    (H : Computes r u (fun x => bytes (h x))) :
    Computes r u (fun x => List.ofFn ((h x).headD (fun _ => false))) :=
  (take input (cat input H (uniformBits input K false)) K).output
    (fun x => V19BootProofTape.bytes_head (h x))

theorem initial (A : Program) (h : ∀ x, List (Bits (k x)))
    (input : Fits r u) (N : Computes r u (digits n)) :
    Commands r u (fun x => gatesOf ((V19SendProofPlan.initial A (n x) (k x)).word (h x))) :=
  (V19SendProofCode.initial A input N).2.2

theorem prepare (A : Program) (h : ∀ x, List (Bits (k x)))
    (input : Fits r u) (N : Computes r u (digits n))
    (T : Computes r u (fun x => record (t x))) (C : Computes r u c) :
    Commands r u (fun x =>
      gatesOf ((V19SendProofPlan.prepare A (n x) (k x) (t x) (c x)).word (h x))) :=
  (V19SendProofCode.prepare A input N T C).2.1

theorem send (A : Program) (h : ∀ x, List (Bits (k x))) (input : Fits r u)
    (N : Computes r u (digits n)) (K : Computes r u (digits k)) (J : Computes r u (digits j))
    (T : Computes r u (fun x => record (t x))) (C : Computes r u c)
    (H : Computes r u (fun x => bytes (h x))) :
    let P := fun x => V19SendProofPlan.send A (n x) (k x) (j x) (t x) (c x)
    Commands r u (fun x => gatesOf ((P x).word (h x))) ∧
    Computes r u (fun x => encode ((P x).output (h x))) := by
  have D := V19SendProofCode.send A input N J T C
  have R := result A (fun x => (h x).headD (fun _ => false)) input N D (first h input K H)
  exact ⟨D.2.1,serialize input (decode input R)⟩

theorem read (A : Program) (h : ∀ x, List (Bits (k x))) (input : Fits r u)
    (N : Computes r u (digits n)) (K : Computes r u (digits k))
    (T : Computes r u (fun x => record (t x))) (C : Computes r u c)
    (H : Computes r u (fun x => bytes (h x))) :
    let P := fun x => V19SendProofPlan.read A (n x) (k x) (t x) (c x)
    Commands r u (fun x => gatesOf ((P x).word (h x))) ∧
    Computes r u (fun x => [(P x).output (h x)]) :=
  ⟨(V19SendProofCode.read A input N T C).2.1,
    V19SendProofObserver.read A (fun x => (h x).headD (fun _ => false))
      input N T C (first h input K H)⟩

end
end OwfCommit.V19SendProofUniform
