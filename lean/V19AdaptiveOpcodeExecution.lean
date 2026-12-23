import V19AdaptiveOpcode
import V19AdaptiveInstructionSelectorCompare

/-! A physical controller for one instruction in the original v19 gate
format. The data gate, its operands and its adjoint flag are all
selected by the saved bytes. The remaining suffix is untouched. -/
namespace OwfCommit.V19AdaptiveOpcodeExecution

open ClassicalInteraction Matrix SimulatorCost V19FiniteGateSet
open V19AdaptiveOpcode (Count tests index)
open V19AdaptiveInstructionLayerDictionary (instructions entry)
open V19AdaptiveInstructionLayer (sector savedWire selected)
open V19OpeningNativeControl (bits dataWire enableWire scratchWire)
open V19OpeningControlledGate (Word)
open V19ReversibleTransducerLogic (Layout eval read)
open V19CHVStartupWirePadding (padWord)

open private OwfCommit.V19AdaptiveInstructionLayer.coord OwfCommit.V19AdaptiveInstructionLayer.coord_at
  OwfCommit.V19AdaptiveInstructionLayer.controlled_initialized
  OwfCommit.V19AdaptiveInstructionLayer.selectedWithin from V19AdaptiveInstructionLayer
open private OwfCommit.V19OpeningNativeControl.data_ne_enable OwfCommit.V19OpeningNativeControl.data_ne_scratch
  OwfCommit.V19OpeningNativeControl.enable_ne_scratch from V19OpeningNativeControl
open private OwfCommit.NativeResponseSectors.multiply_insert from NativeResponseSectors

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

def layout (q m : ℕ) : Layout (q+m+2) m 1 where
  input := ⟨savedWire q,fun i j h => Fin.ext <| Nat.add_left_cancel
    (show q+i.val = q+j.val from congrArg Fin.val h)⟩
  output := ⟨fun _ => enableWire (q+m),fun _ _ _ => Subsingleton.elim _ _⟩
  spare := scratchWire (q+m)
  input_ne_output i _ := OwfCommit.V19OpeningNativeControl.data_ne_enable (Fin.natAdd q i)
  input_ne_spare i := OwfCommit.V19OpeningNativeControl.data_ne_scratch (Fin.natAdd q i)
  output_ne_spare _ := OwfCommit.V19OpeningNativeControl.enable_ne_scratch _

def toggleFor (q : ℕ) {m : ℕ} (F : List (V19ReversibleTransducerLogic.Test m)) := V19ReversibleTransducerLogic.word (layout q m) (fun _ => F)

private theorem apply_bits {q m : ℕ} (F : List (V19ReversibleTransducerLogic.Test m)) (b : Bool) (x : Bits q) (p : Bits m) :
    V19ReversibleTransducerLogic.apply (layout q m) (fun _ => F) (bits b (Fin.append x p)) =
      bits (xor b (eval F p)) (Fin.append x p) := by
  let L := layout q m
  let f := fun _ : Fin 1 => F
  let v := bits b (Fin.append x p)
  have input : read L v = p := by
    funext k
    change bits b (Fin.append x p) (dataWire (Fin.natAdd q k)) = _
    rw [V19OpeningNativeControl.bits_data,Fin.append_right]
  funext k
  refine Fin.addCases (fun j => ?_) (fun j : Fin 2 => ?_) k
  · exact (V19ReversibleTransducerLogic.apply_other L f v (dataWire j)
      (fun _ => OwfCommit.V19OpeningNativeControl.data_ne_enable j)).trans
      ((V19OpeningNativeControl.bits_data b _ j).trans (V19OpeningNativeControl.bits_data _ _ j).symm)
  · fin_cases j
    · change V19ReversibleTransducerLogic.apply L f v (L.output 0) = _
      rw [V19ReversibleTransducerLogic.apply_output,input]
      change xor (bits b _ (enableWire _)) _ = bits _ _ (enableWire _)
      simp [f]
    · change V19ReversibleTransducerLogic.apply L f v L.spare = _
      rw [V19ReversibleTransducerLogic.apply_spare]
      change bits b _ (scratchWire _) = bits _ _ (scratchWire _)
      simp

noncomputable section
local notation "J[" q "," p "," b "]" => ProverResponseLaw.insert (OwfCommit.V19AdaptiveInstructionLayer.coord q p b)

theorem toggleFor_initialized {q m : ℕ} (F : List (V19ReversibleTransducerLogic.Test m)) (p : Bits m) (b : Bool) :
    run (toggleFor q F) * J[q,p,b] = J[q,p,xor b (eval F p)] := by
  ext j k : 1
  obtain ⟨x,rfl⟩ := (basis q).surjective k
  obtain ⟨y,rfl⟩ := (basis (q+m+2)).surjective j
  rw [OwfCommit.NativeResponseSectors.multiply_insert,OwfCommit.V19AdaptiveInstructionLayer.coord_at]
  simp only [toggleFor,V19ReversibleTransducerLogic.entry,apply_bits,ProverResponseLaw.insert,
    OwfCommit.V19AdaptiveInstructionLayer.coord_at,(basis (q+m+2)).injective.eq_iff]

end

abbrev toggle (q m : ℕ) (i : Fin (Count q)) := toggleFor q (tests q m i)

def guarded {q m : ℕ} (F : List (V19ReversibleTransducerLogic.Test m)) (ops : Word q) : Word (q+m+2) :=
  toggleFor q F ++ V19OpeningNativeControl.word (padWord m ops) ++ toggleFor q F

def block (q m : ℕ) (i : Fin (Count q)) : Word (q+m+2) :=
  toggle q m i ++ V19OpeningNativeControl.word (padWord m (entry q i)) ++ toggle q m i

def word (q m : ℕ) : Word (q+m+2) := (List.finRange (Count q)).flatMap (block q m)

private def comparisonCost (q : ℕ) := 2*(4+3*q)+(4+3*q+1)^3

theorem word_length (q m : ℕ) : (word q m).length ≤
    (2*(2*(4+3*q)+(4+3*q+1)^3)+64) * (2*(3*q+q*q+q*(q*q))) := by
  have one (i : Fin (Count q)) : (toggle q m i).length ≤ comparisonCost q := by
    have h := V19ReversibleTransducerLogic.word_length (layout q m) (fun _ => tests q m i)
      (4+3*q) (fun _ => V19AdaptiveOpcode.operands_bounded q m i)
    have factor := V19AdaptiveOpcode.at_most_one q m i
    rw [Fintype.sum_unique] at h
    exact (h.trans (Nat.mul_le_mul_left _ factor)).trans_eq (Nat.mul_one _)
  have each (i : Fin (Count q)) : (block q m i).length ≤ 2*comparisonCost q+64 := by
    have control := V19OpeningNativeControl.word_length (padWord m (entry q i))
    simp only [V19CHVStartupWirePadding.padWord_length,entry,List.length_cons,List.length_nil] at control
    simp only [block,List.length_append,entry]
    have bound := one i
    omega
  have count (slots : List (Fin (Count q))) : (slots.flatMap (block q m)).length ≤
      (2*comparisonCost q+64)*slots.length := by
    induction slots with
    | nil => simp
    | cons i rest ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
      exact (Nat.add_le_add (each i) ih).trans_eq (Nat.add_comm _ _)
  apply (count (List.finRange (Count q))).trans
  rw [List.length_finRange]
  exact Nat.mul_le_mul_left _ (V19AdaptiveInstructionLayerDictionary.instructions_length q)

noncomputable section
local notation "E[" q "," p "]" => ProverResponseLaw.insert (sector q p)

theorem guarded_initialized {q m : ℕ} (F : List (V19ReversibleTransducerLogic.Test m)) (ops : Word q) (p : Bits m) :
    run (guarded F ops) * E[q,p] = E[q,p] * run (if eval F p then ops else []) := by
  change run (toggleFor q F ++ V19OpeningNativeControl.word (padWord m ops) ++ toggleFor q F) *
    ProverResponseLaw.insert (OwfCommit.V19AdaptiveInstructionLayer.coord q p false) = _
  simp only [run_append,Matrix.mul_assoc,toggleFor_initialized,OwfCommit.V19AdaptiveInstructionLayer.controlled_initialized]
  rw [← Matrix.mul_assoc,toggleFor_initialized]
  cases flag : eval F p <;> simp [run,sector]

theorem block_initialized {q m : ℕ} (i : Fin (Count q)) (p : Bits m) :
    run (block q m i) * E[q,p] = E[q,p] * run (if eval (tests q m i) p then entry q i else []) :=
  guarded_initialized (tests q m i) (entry q i) p

theorem initialized {q m : ℕ} (p : Bits m) :
    run (word q m) * E[q,p] = E[q,p] * run (selected (entry q) (fun i => eval (tests q m i) p)) := by
  have law (slots : List (Fin (Count q))) : run (slots.flatMap (block q m)) * E[q,p] =
      E[q,p] * run (slots.flatMap (fun i => if eval (tests q m i) p then entry q i else [])) := by
    induction slots with
    | nil => simp [run]
    | cons i rest ih =>
      simp only [List.flatMap_cons,run_append]
      rw [Matrix.mul_assoc,block_initialized,← Matrix.mul_assoc,ih,Matrix.mul_assoc]
  exact law _

/-- The literal instruction at the front of the byte stream acts on the
data. Both the program register and the work wires are restored. -/
theorem executes {q m : ℕ} (p : Bits m) (s : Step gates (2^q)) (tail : Message)
    (starts : List.ofFn p = V19GateStream.encodeStep (V19GateStream.rawStep s) ++ tail) :
    run (word q m) * E[q,p] = E[q,p] * step s := by
  rw [initialized,V19AdaptiveOpcode.decoded s p tail starts,V19AdaptiveInstructionLayer.selected_oneHot]
  simp only [entry,V19AdaptiveOpcode.instruction_index,run,Matrix.one_mul]

end
end OwfCommit.V19AdaptiveOpcodeExecution
