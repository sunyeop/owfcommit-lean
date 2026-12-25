import V19SourceDeviceProofParse
import V19ClosingProofObserver
import V19EndProofSign

/-! The second-branch detector signs are uniformly computed on the actual
sender register, for any interpreted sender program. -/
namespace OwfCommit.V19SourceDeviceProof

open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofJoin V19RoutineProofSlice
open V19RoutineProofRelease (literal)
open V19RoutineProofHistory (History)
open V19HonestProofCases (Bit)
open V19FairTapeMachine (WidthCode)
open V19PublicKey V19IndexedWireHash
open HonestOpening TwoPhaseCommitment CopySetup NativeSenderOpening V19SecondReadout
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 2200
attribute [local irreducible] V19Grid.schedule

variable {X : Type} {r n : X → ℕ} {u : X → Word}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}

local notation "A" => V19Grid.schedule I.wire f
local notation "M" => (A).copies

variable (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d)

open V19UniformSender (Program interpreter width)
open V19FiniteGateSet (basis)
open V19ClosingProof (observe)
open ClassicalInteraction

section Program
variable (P : BitProtocol) (H : Program) {i : ∀ x, Fin ((V19Grid.schedule I.wire f).copies.count (n x))}
local notation "R₀" => V19Abort.rule I.wire f
local notation "P₀" => (R₀).protocol (M).protocol
local notation "S" => interpreter.circuit P H

include hf C W in
theorem data (p : ∀ x, Position (S (n x)) P₀ (n x))
    (D : ∀ x, Row A R₀ (n x) (i x) (localTest (S (n x)) P₀ (n x) (p x)))
    (j : ∀ x, Fin (2^(width H (n x))))
    (input : Fits r u) (N : Computes r u (digits n))
    (J : Computes r u (digits fun x => (i x).val))
    (T : History r u (fun x => (p x).transcript))
    (U : Computes r u (fun x => (p x).control))
    (B : Computes r u (fun x => List.ofFn ((basis (width H (n x))).symm (j x)))) :
    Bit r u (fun x => (D x).accepted (j x)) ∧
    (∀ b : Bool, Bit r u (fun x => (D x).pick b (j x))) ∧
    Bit r u (fun x => phaseBit (D x) (j x)) := by
  obtain ⟨bit,word⟩ := observe P H input N T U (j := j) B
  have td : History r u (fun x => (D x).transcript) := by
    have e : (fun x => (D x).transcript) = (fun x => (p x).transcript) :=
      funext fun x => ((D x).transcript_eq (j x)).symm
    rw [e]
    exact T
  have ok : Bit r u (fun x => (D x).accepted (j x)) :=
    V19HonestProofStop.verify hf C W input N td word bit
  exact ⟨ok,fun b => pick D j input J word ok (b := fun _ => b) (literal input [b]),
    phase C W D j input N J word ok⟩

include hf C W in
theorem uniform (p : ∀ x, Position (S (n x)) P₀ (n x))
    (D : ∀ x, Row A R₀ (n x) (i x) (localTest (S (n x)) P₀ (n x) (p x)))
    (_input : Fits r u) (N : Computes r u (digits n))
    (J : Computes r u (digits fun x => (i x).val))
    (T : History r u (fun x => (p x).transcript))
    (U : Computes r u (fun x => (p x).control)) :
    V19EndProofSign.Uniform r u (p := fun x => width H (n x))
      (fun x b => (D x).accepted (basis _ b)) ∧
    V19EndProofSign.Uniform r u (p := fun x => width H (n x))
      (fun x b => (D x).pick true (basis _ b)) ∧
    V19EndProofSign.Uniform r u (p := fun x => width H (n x))
      (fun x b => phaseBit (D x) (basis _ b)) := by
  have allData {Y : Type} {s : Y → ℕ} {z : Y → Word}
      (q : Y → X) (b : ∀ y, Bits (width H (n (q y))))
      (h : Fits s z) (scale : Computes s z (digits fun y => r (q y)))
      (source : Computes s z (fun y => u (q y))) (B : Computes s z (fun y => List.ofFn (b y))) :=
    let j := fun y => basis (width H (n (q y))) (b y)
    have coords : Computes s z (fun y => List.ofFn ((basis (width H (n (q y)))).symm (j y))) :=
      B.output (fun y => by simp only [j,Equiv.symm_apply_apply])
    have bound := size h scale
    data hf C W P H (n := fun y => n (q y)) (i := fun y => i (q y))
      (fun y => p (q y)) (fun y => D (q y)) j h
      (source.seq ((N.restrict q).raise bound)) (source.seq ((J.restrict q).raise bound))
      (source.seq ((T.restrict q).raise bound)) (source.seq ((U.restrict q).raise bound)) coords
  refine ⟨?_,?_,?_⟩
  · intro Y s z q b h R V B
    exact (allData q b h R V B).1
  · intro Y s z q b h R V B
    exact (allData q b h R V B).2.1 true
  · intro Y s z q b h R V B
    exact (allData q b h R V B).2.2

end Program
end
end OwfCommit.V19SourceDeviceProof
