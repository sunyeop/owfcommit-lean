import OwfCommit.Circuits.Embedding.Basis
import OwfCommit.Circuits.Turing.TMReverseNetwork

/-!
# Supplying only the image on input wires

All other qubits start in zero. A public sequence of X gates writes
the unary marker used by the compiler. Its adjoint erases the marker.
Both equations hold on the whole data subspace, including the cases
of an empty input, an empty data register or a zero security parameter.
-/
namespace OwfCommit.CircuitStandard

open CircuitBasis (ports input input_desc payload payload_list born born_apply)
open CoherentSimulationShape (bits of_bits)
open VerifierInputWalk (Steps)
open StackProgramUnary (ones)
open FiniteGateSet (basis)
open UniformInverter (zeroBasis)
open SimulatorCost Matrix
open ProverResponseLaw (insert)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {d c : ℕ → ℕ}

def image (c : ℕ → ℕ) (n : ℕ) (y : Bits (d n)) : Bits (ports d c n) :=
  bits _ (List.replicate n false ++ false :: (List.ofFn y ++ List.replicate (c n) false))

theorem image_list (n : ℕ) (y : Bits (d n)) :
    List.ofFn (image (d := d) c n y) =
      List.replicate n false ++ false :: (List.ofFn y ++ List.replicate (c n) false) :=
  of_bits (by simp [ports,CircuitBasis.headWidth]; omega)

def mark (q m a n : ℕ) : Steps (q+(m+a)) :=
  SimulatorCoinsInitWord.write (q+(m+a)) q (ones n)

theorem mark_length (q m a n : ℕ) : (mark q m a n).length ≤ n :=
  (SimulatorCoinsInitWord.write_length (ones n)).trans_eq (by simp [ones])

theorem mark_action (q a n : ℕ) (y : Bits (d n)) :
    run (mark q (ports d c n) a n) * insert (input q a (image (d := d) c n y)) =
      insert (input q a (payload (d := d) (c := c) n y (fun _ => false))) := by
  have h := SimulatorCoinsInit.start_eq (header := ones n) (b := q) (c := 0)
    (input q a (image (d := d) c n y))
    (fun _ => input q a (payload (d := d) (c := c) n y (fun _ => false)))
    (fun i => List.ofFn ((basis q).symm i))
    (false :: (List.ofFn y ++ List.replicate (c n) false ++ List.replicate a false))
    (fun _ => List.length_ofFn)
    (fun i => by rw [input_desc,image_list]; simp [ones,List.append_assoc])
    (fun z i => by rw [input_desc,payload_list]; simp [WordAlgorithmPair.pack,List.append_assoc])
  rw [Fintype.sum_unique,pow_zero,one_smul] at h
  simpa only [mark,SimulatorCoinsInit.init,SimulatorCoinsInitWord.draw,List.finRange_zero,
    List.flatMap_nil,List.append_nil] using h

theorem erase_action (q a n : ℕ) (y : Bits (d n)) :
    run (backward (mark q (ports d c n) a n)) *
      insert (input q a (payload (d := d) (c := c) n y (fun _ => false))) =
        insert (input q a (image (d := d) c n y)) := by
  have h := run_unitary (backward (mark q (ports d c n) a n))
  rw [run_backward,conjTranspose_conjTranspose] at h
  rw [← mark_action,run_backward,← Matrix.mul_assoc,h,Matrix.one_mul]

theorem born_prefix {q m a : ℕ} (x z : Bits m) (v w : Steps (q+(m+a)))
    (h : run v * insert (input q a x) = insert (input q a z)) :
    born q a x (v ++ w) = born q a z w := by
  have cont : run (v ++ w) * insert (input q a x) = run w * insert (input q a z) := by
    rw [run_append,Matrix.mul_assoc,h]
  ext j
  have col := congrFun (congrFun cont j) (zeroBasis q)
  simp only [Matrix.mul_apply,ProverResponseLaw.insert,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true] at col
  rw [born_apply,born_apply,col]

end
end OwfCommit.CircuitStandard
