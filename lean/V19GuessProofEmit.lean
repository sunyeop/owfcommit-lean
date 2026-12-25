import V19GuessProofTerminal
import V19ClosingProofUniform

/-! Uniform observer, verification, parity and selected share circuits on the received sender control and transcript. -/
namespace OwfCommit.V19GuessProofEmit

open ClassicalInteraction Matrix CompilerTarget TwoPhaseCommitment
open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofJoin V19RoutineProofSlice
open V19RoutineProofBit V19RoutineProofSub
open V19RoutineProofHistory (History)
open V19HonestProofCases (Bit)
open V19FairTapeMachine (WidthCode)
open V19PublicKey V19IndexedWireHash
open V19UniformSender (Program width)
open V19FiniteGateSet (basis)
open V19GuessProofTerminal (Good snapshot)
open V19GuessProofBody (Body Built)
open V19GuessProofShares (check sign pick vector)
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 2200
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] V19Grid.schedule

open private OwfCommit.V19ClosingProof.parity_word from V19ClosingProofPhase

variable {X : Type} {r n : X → ℕ} {u c : X → Word} {t : X → Transcript}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}

local notation "S" => V19Grid.schedule I.wire f
local notation "P₀" => V19PublicTheorem.protocol I.wire f
local notation "R₀" => V19Abort.rule I.wire f

variable (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (A : Program)
    {b : ∀ x, Fin ((V19Grid.schedule I.wire f).componentsPred (n x)+1)}

local notation "view[" x "]" => snapshot P₀ A (n x) (t x) (c x)

include hf C W in
theorem entry (input : Fits r u) (N : Computes r u (digits n))
    (J : Computes r u (digits fun x => (b x).val))
    (T : History r u t) (U : Computes r u c)
    (y : ∀ x, Bits (width A (n x))) (B : Computes r u (fun x => List.ofFn (y x))) :
    Bit r u (fun x => check S R₀ (n x) (view[x]) (basis _ (y x))) ∧
    Bit r u (fun x => sign S (n x) (b x) (view[x]) (basis _ (y x))) ∧
    Bit r u (fun x => pick S (n x) (b x) (view[x]) (basis _ (y x))) := by
  let j := fun x => basis _ (y x)
  have X : Computes r u (fun x => List.ofFn ((basis _).symm (j x))) :=
    B.output (fun x => by simp only [j,Equiv.symm_apply_apply])
  obtain ⟨btn,msg⟩ := V19ClosingProof.observe P₀ A input N T U (j := j) X
  have ok := V19HonestProofStop.verify hf C W input N T msg btn
  have cal := V19HonestProofPrograms.build f C W input N
  have L := V19HonestProofSlots.shares (S).copies (n := n) input msg cal.repetitions
    (plus input cal.components (number input 1))
  exact ⟨ok,OwfCommit.V19ClosingProof.parity_word input (take input L J),
    readBit (i := b) (v := fun x => vector S (n x) (view[x]) (j x)) input L J⟩

include hf C W in
theorem build (input : Fits r u) (R : Computes r u (digits r)) (N : Computes r u (digits n))
    (J : Computes r u (digits fun x => (b x).val))
    (T : History r u t) (U : Computes r u c) :
    ∃ D : ∀ x, Body (width A (n x)), Built r u D ∧
      ∀ x, Good S R₀ A (n x) (b x) (t x) (c x) (D x) := by
  have allData {Y : Type} {s : Y → ℕ} {z : Y → Word}
      (q : Y → X) (y : ∀ i, Bits (width A (n (q i))))
      (h : Fits s z) (scale : Computes s z (digits fun i => r (q i)))
      (source : Computes s z (fun i => u (q i))) (B : Computes s z (fun i => List.ofFn (y i))) :=
    have bound := size h scale
    entry hf C W A (n := fun i => n (q i)) (b := fun i => b (q i))
      (t := fun i => t (q i)) (c := fun i => c (q i)) h (source.seq ((N.restrict q).raise bound))
      (source.seq ((J.restrict q).raise bound)) (source.seq ((T.restrict q).raise bound))
      (source.seq ((U.restrict q).raise bound)) y B
  have D := (V19DecodeProofSource.source input A N).1
  refine V19GuessProofBody.build input R D (fun x => check S R₀ (n x) (view[x]))
    (fun x => sign S (n x) (b x) (view[x])) (fun x => pick S (n x) (b x) (view[x])) ?_ ?_ ?_
  · intro Y s z q y h S₁ U₁ B
    exact (allData q y h S₁ U₁ B).1
  · intro Y s z q y h S₁ U₁ B
    exact (allData q y h S₁ U₁ B).2.1
  · intro Y s z q y h S₁ U₁ B
    exact (allData q y h S₁ U₁ B).2.2

end
end OwfCommit.V19GuessProofEmit
