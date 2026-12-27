import OwfCommit.Circuits.Printing.Preface
import OwfCommit.Circuits.Printing.Tag

/-!
# Loading a public tag into clean wires

The shift of the data by the combined tag and bank width is just a port
convention. The actual nonzero bits are written by X gates in the word.
This column identity works on superpositions, including all phases.
-/
namespace OwfCommit.PrintedCircuit

open CircuitBasis (input prepare prepare_matrix)
open FiniteGateSet (basis)
open CircuitBorn (zero_index)
open UniformInverter (zeroBasis)
open CircuitSimulatorTrace (wires)
open VerifierInputWalk (Steps)
open RewindCircuit (Rect)
open Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 2600

variable {p m a q d : ℕ}

def placedInput (h : p+(m+a) = q) (fit : d ≤ 2^p) (b : Bits m) : Rect d (2^q) :=
  fun i j => if i = Fin.cast (congrArg (fun s : ℕ => 2^s) h)
    (input p a b (Fin.castLEEmb fit j)) then 1 else 0

theorem moved_input (h : p+(m+a) = q) (fit : d ≤ 2^p) (b : Bits m) :
    SimulatorCost.run (move h (prepare p a b)) * placedInput h fit (fun _ => false) =
      placedInput h fit b := by
  subst q
  ext i j : 1
  have e := congrArg (fun M : Rect (2^p) (2^(p+(m+a))) => M i (Fin.castLEEmb fit j))
    (prepare_matrix p a b)
  change (SimulatorCost.run (prepare p a b) *
    placedInput (a := a) rfl fit (fun _ : Fin m => false)) i j = _
  simpa only [Matrix.mul_apply,placedInput,Fin.cast_refl,id_eq,ProverResponseLaw.insert] using e

theorem placed_entry (h : p+(m+a) = q) (fit : d ≤ 2^p) (b : Bits m)
    (i : Fin (2^q)) (j : Fin d) :
    placedInput h fit b i j =
      if i.val = j.val * 2^(m+a) + (basis m b).val * 2^a then 1 else 0 := by
  have value : (input p a b (Fin.castLEEmb fit j)).val =
      j.val * 2^(m+a) + (basis m b).val * 2^a := by
    simp only [input,Function.Embedding.coeFn_mk,pair_val,
      CanonicalFlagCoordinates.basis_append_val]
    change j.val * 2^(m+a) + ((basis m b).val * 2^a + (zeroBasis a).val) = _
    rw [zero_index,Fin.val_zero,Nat.add_zero]
  unfold placedInput
  simp only [← Fin.val_inj,Fin.val_cast,value]

abbrev roomDim (x : Message) (d a : ℕ) := (d*StatementRegister.width x)*2^a

theorem layout (x : Message) (a : ℕ) (hd : 2^wires d = d) :
    wires d + (2*x.length+1+a) = wires (roomDim x d a) := by
  have z : roomDim x d a = 2^(wires d+(2*x.length+1+a)) := by
    rw [roomDim,StatementRegister.width_eq_pow,pow_add 2 (wires d),pow_add 2 (2*x.length+1),hd,
      Nat.mul_assoc]
  rw [z]
  exact (Nat.clog_pow _ _ Nat.one_lt_two).symm

def header (x : Message) (a : ℕ) (hd : 2^wires d = d) : Steps (wires (roomDim x d a)) :=
  move (layout x a hd) (prepare (wires d) a (tag x))

def clean (x : Message) (d a : ℕ) : Rect d (2^wires (roomDim x d a)) :=
  fun i j => if i.val = j.val * 2^(2*x.length+1+a) then 1 else 0

theorem load (x : Message) (a : ℕ) (hd : 2^wires d = d) :
    SimulatorCost.run (header x a hd) * clean x d a =
      placedInput (layout x a hd) hd.ge (tag x) := by
  have e : clean x d a = placedInput (layout x a hd) hd.ge (fun _ => false) := by
    ext i j : 1
    rw [placed_entry]
    change _ = if i.val = j.val * 2^(2*x.length+1+a) +
      (zeroBasis (2*x.length+1)).val * 2^a then 1 else 0
    rw [zero_index,Fin.val_zero,zero_mul,add_zero]
    rfl
  rw [e,header,moved_input]

end
end OwfCommit.PrintedCircuit
