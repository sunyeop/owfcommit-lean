import OwfCommit.Extraction.QueryReadout.Answer
import OwfCommit.Extraction.SenderMemory.Sign

/-! Reuse the computations on the recovered input and the new basis bits
for each of the three signs and the final readout. -/
namespace OwfCommit.QueryReadout
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin WordAlgorithmSlice
open WordAlgorithmPair WordAlgorithmBit WordAlgorithmSub WordAlgorithmCompare
open WordAlgorithmRelease (literal)
open HonestImplementationBits (both neg)
open WordAlgorithmPredicate
open WordAlgorithmHistory (History tailPart)
open WordAlgorithmGather (same)
open HonestImplementationCases (Some Bit defaultCase andThen)
open HonestImplementationHeaders (Widths)
open HonestImplementationSlots (slot)
open HonestImplementationPacket (masked masked_data)
open FairTapeMachine (WidthCode)
open PublicHashKey IndexedWireHash
open HonestOpening TwoPhaseCommitment CopySetup NativeSenderOpening OpeningReadout
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 2200
attribute [local irreducible] ProtocolGrid.schedule

variable {X : Type} {r n : X → ℕ} {u : X → Word}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}

local notation "A" => ProtocolGrid.schedule I.wire f
local notation "M" => (A).copies

variable (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d)

open SenderMachine (Program interpreter width)
open SenderMemoryEffects (answerOf)
open FiniteGateSet (basis)

section Program
variable (H : Program) {i : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).copies.count (n x))}
local notation "R₀" => ExchangeGrammar.rule I.wire f
local notation "P" => PublicTheorem.protocol I.wire f
local notation "S" => interpreter.circuit P H

include hf C W in
theorem uniform (p : ∀ x, SenderCollision.Terminal A R₀ (S (n x)) (n x))
    (D : ∀ x, Row A R₀ (n x) (i x) (localTest (S (n x)) P (n x) (p x)))
    (positive : ∀ x, 1 ≤ n x)
    (_input : Fits r u) (N : Computes r u (digits n))
    (J : Computes r u (digits fun x => (i x).val))
    (T : History r u (fun x => (p x).transcript))
    (U : Computes r u (fun x => (p x).control)) :
    SenderMemorySign.Uniform r u (p := fun x => width H (n x))
      (fun x b => (D x).accepted (basis _ b)) ∧
    SenderMemorySign.Uniform r u (p := fun x => width H (n x))
      (fun x b => (D x).pick true (basis _ b)) ∧
    SenderMemorySign.Uniform r u (p := fun x => width H (n x))
      (fun x b => phaseBit (D x) (basis _ b)) ∧
    CircuitReadoutCodeBlock.Uniform r u (q := fun x => width H (n x)) (v := fun x => F.width (n x))
      (fun x b => answerOf (D x) (positive x) (basis _ b)) := by
  have allData {Y : Type} {s : Y → ℕ} {z : Y → Word}
      (q : Y → X) (b : ∀ y, Bits (width H (n (q y))))
      (h : Fits s z) (scale : Computes s z (digits fun y => r (q y)))
      (source : Computes s z (fun y => u (q y))) (B : Computes s z (fun y => List.ofFn (b y))) :=
    let j := fun y => basis (width H (n (q y))) (b y)
    have coords : Computes s z (fun y => List.ofFn ((basis (width H (n (q y)))).symm (j y))) :=
      B.output (fun y => by simp only [j,Equiv.symm_apply_apply])
    have bound := size h scale
    data hf C W H (n := fun y => n (q y)) (i := fun y => i (q y))
      (fun y => p (q y)) (fun y => D (q y)) j (fun y => positive (q y)) h
      (source.seq ((N.restrict q).raise bound)) (source.seq ((J.restrict q).raise bound))
      (source.seq ((T.restrict q).raise bound)) (source.seq ((U.restrict q).raise bound)) coords
  refine ⟨?_,?_,?_,?_⟩
  · intro Y s z q b h R V B
    exact (allData q b h R V B).1
  · intro Y s z q b h R V B
    exact (allData q b h R V B).2.1 true
  · intro Y s z q b h R V B
    exact (allData q b h R V B).2.2.1
  · intro Y s z q b h R V B
    exact (allData q b h R V B).2.2.2.2

end Program
end
end OwfCommit.QueryReadout
