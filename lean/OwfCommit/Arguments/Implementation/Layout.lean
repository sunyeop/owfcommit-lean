import OwfCommit.Arguments.Implementation.Exchange

/-! Generate either response reflection in the common register layout, including the private borrowed wire, zero-padded environment and the two flag addresses. -/
namespace OwfCommit.ArgumentImplementationLayout

open ClassicalInteraction
open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmFlush WordAlgorithmGrowth WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticPacket (cat)
open UniformWordMachine (Machine Result)
open HonestImplementationBits (len)
open WordAlgorithmSum (numEq)
open NPRowCodec (encodeNat encodeTranscript)
open RoundInputCodeBinary (encoded number_of_repr)
open WordAlgorithmScan (wrap project scan)
open GraphWire (frame encodeVector)
open GateArithmeticTable (room lift)
open WordAlgorithmSequence (serial Data)
open FiniteGateSet
open GateStream (rawStep encodeStep encodeWord)
open SimulatorCost (Step)
open VerifierInputList (Commands)
open WordAlgorithmList (concatenate)
open OpeningNativeControl (enableWire scratchWire dataWire)
open FiniteFlagPhase SZKPhaseToggle
open VerifierInputLoad (instructions)
open OpeningCommonLayoutPadding (grow)
open CHVStartupRoutingWires (renameWord)
open WordAlgorithmSum (testLt)
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

open private OwfCommit.OpeningCommonLayout.exchangeFlags from OwfCommit.Opening.OpeningCommonLayout

theorem rename {q t : ℕ} (f : Fin q ≃ Fin t) (w : List (Step gates (2^q))) :
    CircuitWiring.rename f.toEmbedding w = renameWord f w := by
  unfold CircuitWiring.rename renameWord
  apply List.map_congr_left
  rintro ⟨⟨n,d,g⟩,b⟩ _
  obtain rfl : n = q := Nat.pow_right_injective Nat.one_lt_two d
  cases g <;> rfl

theorem address (q : ℕ) (i : Fin (q+2)) :
    (OwfCommit.OpeningCommonLayout.exchangeFlags q true i).val =
      if i.val < q then i.val else if i.val < q+1 then q+1 else q := by
  change (Equiv.swap (enableWire q) (scratchWire q) i).val = _
  by_cases low : i.val < q
  · have a : i ≠ enableWire q := fun h => by
      have eq : i.val = q := congrArg Fin.val h
      omega
    have b : i ≠ scratchWire q := fun h => by
      have eq : i.val = q+1 := congrArg Fin.val h
      omega
    rw [Equiv.swap_apply_of_ne_of_ne a b,ite_eq_left low]
  · rw [ite_eq_right low]
    split
    · have eq : i = enableWire q := Fin.ext (show i.val = q by omega)
      rw [eq,Equiv.swap_apply_left]
      rfl
    · have eq : i = scratchWire q := Fin.ext (show i.val = q+1 by omega)
      rw [eq,Equiv.swap_apply_right]
      rfl

variable {X : Type} {r p e q : X → ℕ} {u : X → Word}

theorem flags (input : Fits r u) (Q : Computes r u (digits q)) (b : Bool) :
    Given r u (fun x => q x+2)
      (fun x i => ones (OwfCommit.OpeningCommonLayout.exchangeFlags (q x) b i).val) := by
  have D := plus input Q (number input 2)
  have h := room input D
  have J := GateArithmeticTable.index input D
  cases b with
  | false => exact J
  | true =>
    have A := lift input D Q
    have B := plus h A (number h 1)
    apply (testLt h J A J (testLt h J B B A)).output
    intro i
    exact congrArg ones (address ..).symm

theorem permute (input : Fits r u) (Q : Computes r u (digits q)) (b : Bool)
    (w : ∀ x, List (Step gates (2^(q x+2))))
    (V : Commands r u (fun x => (w x).map rawStep)) :
    Commands r u (fun x =>
      (renameWord (OwfCommit.OpeningCommonLayout.exchangeFlags (q x) b) (w x)).map rawStep) := by
  have D := plus input Q (number input 2)
  have L := CircuitWiringCommands.commands
    (fun x => (OwfCommit.OpeningCommonLayout.exchangeFlags (q x) b).toEmbedding)
    w input D D (flags input Q b) V
  apply L.output
  intro x
  dsimp only
  rw [rename]

theorem commands (A : ∀ x, Bool → SharedOpening.Word (2^p x) (2^p x))
    (fit : ∀ x b, (A x b).env ≤ e x) (b : Bool) (input : Fits r u)
    (P : Computes r u (digits p)) (E : Computes r u (digits e))
    (S : Computes r u (digits fun x => (A x b).env))
    (V : Commands r u (fun x => instructions (A x b))) :
    Commands r u (fun x => OpeningCommonLayout.raw (A x) (fit x) b) := by
  have W := ArgumentImplementationGrow.grow_code (fun x => A x b) (fun x => fit x b) input P S V
  have D := plus input P (number input 1)
  have H := ArgumentImplementationExchange.canonical
    (fun x => grow (A x b) (fit x b)) (fun _ => Nat.zero_lt_succ _) input D E W
  exact permute input (plus input D E) b
    (fun x => OpeningNativeCanonical.word (Nat.zero_lt_succ (p x)) (grow (A x b) (fit x b))) H

end OwfCommit.ArgumentImplementationLayout
