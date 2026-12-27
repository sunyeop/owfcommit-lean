import OwfCommit.Circuits.Simulation.SimulatorSource
import OwfCommit.Circuits.Simulation.SimulatorDriver

/-!
# Physical preparation of the public statement

Each appended bit starts in state zero and has one X location, whose
classical enable is produced by a length-uniform controller. The product
of these columns, with no gate on the private input, is the embedding
used by the source simulator. Count the inactive X locations as well.
-/
namespace OwfCommit.CircuitSimulatorSource

open Matrix FiniteGateSet
open CircuitGates (Circuit place place_matrix place_word)
open CircuitSimulatorTrace (wires)
open CircuitSimulatorDriver (Decoder)
open WordAlgorithmGrowth WordAlgorithmCalc
open WordAlgorithmRelease (literal)
open WordAlgorithmLoop (Range)
open GateArithmeticPacket (cat)
open SourceSimulator (tagBits tagBits_length prepareBits)

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 600000

private theorem tag_form (x : Message) :
    x.flatMap (fun b => [true,b]) ++ [false] = tagBits x := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [tagBits,← ih]

theorem tag_uniform : CircuitBoolean.Uniform tagBits := by
  apply (CircuitBoolean.uniform_iff _).mpr
  have input : Fits List.length (id : Message → Message) := self _
  have count : Computes List.length (id : Message → Message)
      (WordAlgorithmJoin.digits List.length) := WordAlgorithmLength.length input
  have room := GateArithmeticTable.room input count
  have original := WordAlgorithmPair.tail room
  have bit := WordAlgorithmBit.readBit
    (v := fun i : Range (List.length (α := Bool)) => i.1.get)
    (i := fun i => i.2) room (original.output (fun i => (List.ofFn_get i.1).symm))
    (GateArithmeticTable.index input count)
  have pair := cat room (literal room [true]) bit
  have table := WordAlgorithmTable.table
    (f := fun (x : Message) i => [true,x.get i]) input count pair
  apply (cat input table (literal input [false])).output
  intro x
  have e : (List.finRange x.length).map x.get = x := by
    rw [← List.ofFn_eq_map,List.ofFn_get]
  rw [← tag_form]
  exact congrArg (· ++ [false]) (by
    simpa only [List.flatMap_map,Function.comp_def] using
      congrArg (List.flatMap (fun b => [true,b])) e)

theorem tag_decoder : ∃ D : Decoder, D.run = tagBits :=
  Decoder.of_uniform tag_uniform

def cell (b : Bool) : Circuit 1 :=
  place 1 (if b then [stepOf (.x 0) false] else [])

theorem active_count (b : Bool) : (cell b).word.length = b.toNat := by
  cases b <;> rw [cell,place_word] <;> decide

noncomputable section

theorem cell_zero (b : Bool) (i : Fin (2^1)) :
    (cell b).matrix i 0 = if i.val = b.toNat then 1 else 0 := by
  cases b
  · rw [cell,place_matrix _ _ (by decide)]
    change (1 : Operator (2^1)) i 0 = if i.val = 0 then 1 else 0
    simp only [Matrix.one_apply,Fin.ext_iff,Fin.val_zero]
  · rw [cell,place_matrix _ _ (by decide)]
    simp only [ite_true,SimulatorCost.run,Matrix.one_mul,step_forward]
    obtain ⟨v,rfl⟩ := (basis 1).surjective i
    have z : (0 : Fin (2^1)) = basis 1 (fun _ => false) := rfl
    rw [z,x_entry]
    have one : Function.update (fun _ : Fin 1 => false) 0 (!false) = fun _ => true := by
      funext k
      rw [Subsingleton.elim k 0,Function.update_self]
      rfl
    rw [one]
    have eq : (basis 1 v).val = true.toNat ↔ v = fun _ => true := by
      change (basis 1 v).val = (basis 1 (fun _ => true)).val ↔ _
      rw [← Fin.ext_iff,Equiv.apply_eq_iff_eq]
    simp only [eq]

/-- Coefficient of a private input column after adjoining one initialized
wire per element, with the first bit at the low end. -/
def column : Message → ℕ → ℕ → ℂ
  | [], i, j => if i = j then 1 else 0
  | b :: t, i, j => column t (i/2) j * (cell b).matrix ⟨i%2,by omega⟩ 0

theorem column_entry (v : Message) (i j : ℕ) :
    column v i j = if i = prepareBits v j then 1 else 0 := by
  induction v generalizing i with
  | nil => rfl
  | cons b v ih =>
    rw [column,cell_zero,ih,prepareBits]
    cases b <;> simp only [Bool.toNat_true,Bool.toNat_false,Bool.false_eq_true,ite_true,ite_false] <;>
      split_ifs <;> norm_num <;> omega

theorem physical_write (x : Message) {d : ℕ} (pos : 0 < d) :
    write x pos =
      fun (i : Fin (2^wires (tagged x d))) (j : Fin (2^wires d)) =>
        column (tagBits x) i.val j.val := by
  ext i j : 1
  rw [write_entry,column_entry]

end

/-- The complete one-wire sweep, including disabled locations and
the rectangular address scan. Only the forward X can be enabled. -/
def siteCost := (CircuitGates.wiring 1).length + 10

theorem site_count (b : Bool) : (cell b).size + 10 = siteCost := by
  change 1 * (CircuitGates.wiring 1).length + 10 = _
  exact congrArg (fun k => k+10) (Nat.one_mul _)

/-- Charge the generator, NAND, decoding, and all one-wire sweeps
on top of the existing active-gate register clock. -/
def tagCharge (D : Decoder) (x : Message) :=
  D.cost x.length + siteCost * (tagBits x).length

theorem full_time {V S : Type} {B : V → S} {time : S → ℕ → Message → ℕ → ℕ}
    (D : Decoder) (H : SourceSimulator.Polynomial B time) :
    SourceSimulator.Polynomial B (fun a n x d => time a n x d + tagCharge D x) := by
  intro A
  obtain ⟨c,k,h⟩ := H A
  let X := ℕ × Message × ℕ
  let t (y : X) := SourceSimulator.inputSize y.1 y.2.1 y.2.2
  have text : Poly t (fun y => y.2.1.length) :=
    (self t).mono (fun y => by unfold t SourceSimulator.inputSize; omega)
  have tag : Poly t (fun y => tagCharge D y.2.1) := by
    have bits := ((const _ 2).mul text).add (const _ 1)
    apply ((D.budget_poly text).add ((const _ siteCost).mul bits)).mono
    intro y
    rw [tagCharge,tagBits_length]
    exact Nat.add_le_add (D.cost_le le_rfl) le_rfl
  have old : Poly t (fun y => time (B A) y.1 y.2.1 y.2.2) :=
    ⟨c,k,fun y => (h _ _ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _))⟩
  obtain ⟨a,m,fit⟩ := old.add tag
  refine ⟨a*2^m,m,fun n x d => ?_⟩
  rw [Nat.mul_assoc,← mul_pow]
  exact (fit (n,x,d)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (by simp only [t,SourceSimulator.inputSize]; omega) _))

end OwfCommit.CircuitSimulatorSource
