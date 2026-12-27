import OwfCommit.Circuits.Simulation.SimulatorTag
import OwfCommit.Circuits.Embedding.BasisPrepare
import OwfCommit.Protocol.Traffic.CanonicalFlagCoordinates

/-!
# Wire order of the statement register

The first bit of `tagBits` is least significant. The circuit basis puts
the first wire at the most significant end, so we reverse the full code,
including its terminating zero.
-/
namespace OwfCommit.PrintedCircuit

open FiniteGateSet (basis)
open WordAlgorithmCalc (Fits Computes)
open WordAlgorithmFlush (fits_of_computes)
open SourceSimulator (tagBits tagBits_length prepareBits prepareBits_pack)

noncomputable section

private def lowFirst : (w : Message) → Bits w.length
  | [] => Fin.elim0
  | b :: w => Fin.append (lowFirst w) (fun _ : Fin 1 => b)

private theorem lowFirst_val (w : Message) :
    (basis _ (lowFirst w)).val = prepareBits w 0 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    have bit : (basis 1 (fun _ => b)).val = (if b then 1 else 0) := by cases b <;> rfl
    change (basis (w.length+1) (Fin.append (lowFirst w) (fun _ : Fin 1 => b))).val = _
    rw [CanonicalFlagCoordinates.basis_append_val, ih, bit, prepareBits, pow_one, Nat.mul_comm]

private theorem lowFirst_code (w : Message) :
    List.ofFn (lowFirst w) = w.reverse := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change List.ofFn (Fin.append (lowFirst w) (fun _ : Fin 1 => b)) = _
    rw [List.ofFn_fin_append, ih, List.reverse_cons]
    rfl

def tag (x : Message) : Bits (2*x.length+1) :=
  fun i => lowFirst (tagBits x) (Fin.cast (tagBits_length x).symm i)

theorem tag_val (x : Message) :
    (basis _ (tag x)).val = (StatementRegister.index x).val := by
  have move {p q : ℕ} (e : p = q) (a : Bits q) :
      (basis p (fun i => a (Fin.cast e i))).val = (basis q a).val := by subst q; rfl
  unfold tag
  rw [move (tagBits_length x).symm (lowFirst (tagBits x)), lowFirst_val, prepareBits_pack,
    StatementRegister.pack, Nat.mul_zero, Nat.zero_add]
  rfl

theorem tag_list (x : Message) : List.ofFn (tag x) = (tagBits x).reverse :=
  (List.ofFn_congr (tagBits_length x) (lowFirst (tagBits x))).symm.trans (lowFirst_code _)

theorem tag_code {X : Type} {r : X → ℕ} {u v : X → Message}
    (F : Fits r u) (V : Computes r u v) :
    Computes r u (fun i => List.ofFn (tag (v i))) := by
  have T := (CircuitBoolean.uniform_iff _).mp CircuitSimulatorSource.tag_uniform
  have H : Computes r u (fun i => tagBits (v i)) :=
    V.seq ((T.restrict v).raise (fits_of_computes V F))
  exact (H.seq (WordAlgorithmLength.reverse (fits_of_computes H F))).output
    (fun i => (tag_list (v i)).symm)

end

end OwfCommit.PrintedCircuit
