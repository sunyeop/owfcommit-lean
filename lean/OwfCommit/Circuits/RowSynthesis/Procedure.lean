import OwfCommit.Circuits.RowSynthesis.Commands
import OwfCommit.Circuits.RowSynthesis.Plan

/-! The public fields determine a uniform list of physical commands
and an exact computable bound on gates plus measured workspace. -/
namespace OwfCommit.RowSynthesisProcedure

open ClassicalInteraction
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin
open WordAlgorithmBit (byBit)
open WordAlgorithmSum (numEq)
open WordAlgorithmSequence (count)
open VerifierInputList (Commands)
open VerifierInputLoad (instructions raw)
open SenderMachine (Program)
open PublicHashKey (Index)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open PivotCircuitView (Fields)
open RowSynthesisNative (Inputs Accuracy design sizes)
open RowSynthesisCoin (Coin)
open RowSynthesisPlan (space word bill)
open RowSynthesisLayout (Sizes Sender Num)
open RowSynthesisFeed (scratch provided)
open RowSynthesisCommands (answer joined physical_commands)
open RowSynthesisReform (shape)
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] RowSynthesisCalls.capacity

variable {X : Type} {r : X → ℕ} {u : X → Word}
    {d : ℕ → ℕ} {f : FunctionFamily d} {F : NativeTargetHash.Family} {I : Index F}
    (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (P : BitProtocol) (A : Program)
    {z : X → Fields} {c : X → Coin} {b : X → ℕ} {use : X → Bool} {y : ∀ x, Bits ((z x).w+1)}
    (H : Inputs r u z) (R : Accuracy r u c b)
    (U : Computes r u (fun x => [use x])) (Y : Computes r u (fun x => List.ofFn (y x)))

section Emission

include H R

theorem measured : Num r u (fun x => space hf C W P A (z x) (c x) (b x)) := by
  have S := (sizes R hf C W P A H).1
  exact plus H.input (plus H.input (plus H.input S.workspace S.fields)
    (number H.input 2)) (scratch S)

include U Y

theorem commands : Commands r u (fun x =>
    instructions (word hf C W P A (z x) (c x) (b x) (use x) (y x))) := by
  let Z := fun x => design hf C W P A (z x) (c x) (b x)
  obtain ⟨S,G⟩ : Sizes r u Z ∧ Sender r u Z := sizes R hf C W P A H
  let dim := fun x => (Z x).setup.dim.symm
  let e := fun x => shape (Z x).p (Z x).j (Z x).t (Z x).pad
  have yes := physical_commands dim e (RowSynthesisCommands.joined S G)
  have no := physical_commands dim e (answer S G (provided S (y := y) Y))
  apply (byBit H.input U yes no).output
  intro x
  dsimp only [word]
  cases use x <;> rfl

theorem cost : Num r u (fun x => bill hf C W P A (z x) (c x) (b x) (use x) (y x)) := by
  have Q := measured hf C W P A H R
  have G := count H.input (commands hf C W P A H R U Y)
  exact plus H.input Q (numEq G (fun x => List.length_map raw))

end Emission

open WordAlgorithmGrowth (Poly const)
open WordAlgorithmPair (bounded)
open WordAlgorithmSlice (joinBound)
open PivotCircuitView (unpair)
open PhaseProbeFields (words)
open HonestSuffixCode (point)

/-- The bill is polynomial for every family of bounded public data,
including arbitrary off-path transcripts. The constants do not depend
on the actual values of the target or the recording choice. -/
theorem polynomial (use : X → Bool) (y : ∀ x, Bits ((z x).w+1))
    (N : Poly r (fun x => (z x).n)) (O : Poly r (fun x => (z x).offset))
    (L : Poly r (fun x => (z x).pos)) (B : Poly r (fun x => (z x).w))
    (H : Poly r (fun x => (point ((z x).t,(z x).ctrl)).length))
    (D : Poly r (fun x => (c x).total)) (Q : Poly r b) (h : ∀ x, 0 < b x) :
    Poly r (fun x => bill hf C W P A (z x) (c x) (b x) (use x) (y x)) := by
  have T : Fits r (fun x => point ((z x).t,(z x).ctrl)) := H
  have Y : Fits r (fun x => List.ofFn (y x)) := by
    simp only [Fits,List.length_ofFn]
    exact B.add (const r 1)
  have U : Fits r (fun x => [use x]) := const r 1
  have G : Poly r (fun x => (c x).flips) := D.mono fun x => by
    have := (c x).twice
    omega
  have fit := bounded N (bounded O (bounded L (bounded B (bounded G
    (bounded D (bounded Q (joinBound U (joinBound Y T))))))))
  obtain ⟨n,p⟩ := unpair fit (identity _ _)
  obtain ⟨o,p⟩ := unpair fit p
  obtain ⟨l,p⟩ := unpair fit p
  obtain ⟨w,p⟩ := unpair fit p
  obtain ⟨g,p⟩ := unpair fit p
  obtain ⟨d,p⟩ := unpair fit p
  obtain ⟨b,p⟩ := unpair fit p
  obtain ⟨a,p⟩ := words fit p
  obtain ⟨t,q⟩ := words fit p
  obtain ⟨hist,ctrl⟩ := HonestSuffixCode.fields (q := fun x => ((z x).t,(z x).ctrl)) fit q
  exact size fit (cost hf C W P A (z := z) (c := c) (use := use) (y := y)
    ⟨fit,n,o,l,w,hist,ctrl⟩ ⟨g,d,b,h⟩ a t)

end
end OwfCommit.RowSynthesisProcedure
