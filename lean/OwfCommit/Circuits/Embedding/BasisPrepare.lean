import OwfCommit.Circuits.Embedding.BasisLayout
import OwfCommit.Simulation.Randomness.InitCommands

/-!
# Preparation of a classical input in a fixed register

Address the m input wires between an arbitrary q-qubit data register
and a clean a-qubit suffix. Each set bit needs one X gate. The column
identity preserves all amplitudes of the data register.
-/
namespace OwfCommit.CircuitBasis

open Matrix SimulatorCost FiniteGateSet
open UniformInverter (zeroBasis)
open VerifierInputWalk (Steps)
open SimulatorCoinsInitWord (write)
open CHVStartupWirePadding (pairBasis_apply)
open WordAlgorithmCalc (Fits Computes)
open WordAlgorithmJoin (digits plus)
open VerifierInputList (Commands)
open GateStream (rawStep)
open ProverResponseLaw (insert)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

def prepare (q a : ℕ) {m : ℕ} (x : Bits m) : Steps (q+(m+a)) :=
  write (q+(m+a)) q (List.ofFn x)

theorem prepare_length (q a : ℕ) {m : ℕ} (x : Bits m) :
    (prepare q a x).length ≤ m :=
  (SimulatorCoinsInitWord.write_length (List.ofFn x)).trans_eq List.length_ofFn

theorem input_desc (q a : ℕ) {m : ℕ} (x : Bits m) (i : Fin (2^q)) :
    List.ofFn ((basis _).symm (input q a x i)) =
      List.ofFn ((basis q).symm i) ++ List.ofFn x ++ List.replicate a false := by
  simp only [input,Function.Embedding.coeFn_mk,pairBasis_apply,Equiv.symm_apply_apply,
    List.ofFn_fin_append,List.ofFn_const,List.append_assoc]

theorem input_zero (q m a : ℕ) :
    input q a (fun _ : Fin m => false) (zeroBasis q) = zeroBasis (q+(m+a)) := by
  apply (basis _).symm.injective
  apply List.ofFn_injective
  rw [input_desc]
  simp only [zeroBasis,Equiv.symm_apply_apply,List.ofFn_const,List.replicate_add,
    List.append_assoc]

/-- The whole data subspace is preserved, including its relative phases. -/
theorem prepare_matrix (q a : ℕ) {m : ℕ} (x : Bits m) :
    run (prepare q a x) * insert (input q a (fun _ : Fin m => false)) =
      insert (input q a x) := by
  have h := SimulatorCoinsInit.start_eq (header := List.ofFn x) (b := q) (c := 0)
    (input q a (fun _ : Fin m => false)) (fun _ => input q a x)
    (fun i => List.ofFn ((basis q).symm i)) (List.replicate a false)
    (fun _ => List.length_ofFn)
    (fun i => by rw [input_desc,List.ofFn_const,List.length_ofFn,Nat.add_zero])
    (fun y i => by rw [input_desc,List.ofFn_zero,List.append_nil])
  rw [Fintype.sum_unique,pow_zero,one_smul] at h
  simpa only [prepare,SimulatorCoinsInit.init,SimulatorCoinsInitWord.draw,List.finRange_zero,
    List.flatMap_nil,List.append_nil] using h

/-- Running any subsequent list after the preparation has exactly the
same data columns as supplying the bits directly on the input wires. -/
theorem prepare_continue (q a : ℕ) {m : ℕ} (x : Bits m) (w : Steps (q+(m+a))) :
    run (prepare q a x ++ w) * insert (input q a (fun _ : Fin m => false)) =
      run w * insert (input q a x) := by
  rw [run_append,Matrix.mul_assoc,prepare_matrix]

open private OwfCommit.NativeResponseSectors.multiply_insert from OwfCommit.Extraction.NativeResponseSectors

theorem prepare_entry (q a : ℕ) {m : ℕ} (x : Bits m) (j : Fin (2^(q+(m+a)))) :
    run (prepare q a x) j (zeroBasis _) =
      if j = input q a x (zeroBasis q) then 1 else 0 := by
  rw [← input_zero q m a,← OwfCommit.NativeResponseSectors.multiply_insert
    (run (prepare q a x)) (input q a (fun _ : Fin m => false)) j (zeroBasis q),prepare_matrix]
  rfl

theorem prepare_uniform {X : Type} {r q m a : X → ℕ} {u : X → Message}
    (x : ∀ i, Bits (m i)) (F : Fits r u) (Q : Computes r u (digits q))
    (I : Computes r u (digits m)) (A : Computes r u (digits a))
    (U : Computes r u (fun i => List.ofFn (x i))) :
    Commands r u (fun i => (prepare (q i) (a i) (x i)).map rawStep) :=
  SimulatorCoinsInitCommands.headerCommands F (plus F Q (plus F I A)) Q U

end
end OwfCommit.CircuitBasis
