import OwfCommit.Circuits.Ancillas.SwapBits

/-!
# The exact operator of a logged word

The input and output coordinates both follow the order data, log,
temporary wires. The old matrix entry, including its complex phase,
is unchanged. Only the specified XOR transition has nonzero weight.
-/
namespace OwfCommit.FreshAncilla

open Matrix
open FiniteGateSet (basis)
open VerifierInputWalk (Steps)
open CHVStartupWirePadding (pairBasis padWord run_pad_entry)
open CircuitExchange (act word action row involutive)
open SimulatorCoinsInitWord (write)
open CircuitOracle (addBits add_twice addMatrix)
open TranscriptCircuit (write_suffix add_suffix)
open SimulatorCost (run run_append)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 760000
set_option maxRecDepth 2500

variable (q w b : ℕ) (le : w ≤ b) (A : Steps (q+w)) (mask : Bits b)

private theorem run_cast {m n : ℕ} (e : m = n) (B : Steps m) (i j : Fin (2^n)) :
    run (e ▸ B : Steps n) i j =
    run B (Fin.cast (congrArg (2^·) e).symm i) (Fin.cast (congrArg (2^·) e).symm j) := by
  subst n
  rfl

private theorem swap_both (p a d l : ℕ) (left : a+l ≤ d) (right : d+l ≤ p)
    (U : Operator (2^p)) (x y : Bits p) :
    let S := run (word p a d l left right)
    (S * U * S) (basis p x) (basis p y) =
      U (basis p (act p a d l left right x)) (basis p (act p a d l left right y)) := by
  dsimp only
  have r := row p a d l left right (act p a d l left right x)
  rw [involutive p a d l left right x] at r
  rw [Matrix.mul_apply]
  simp only [action,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [Matrix.mul_apply]
  simp only [r,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem arranged_entry (i j : Fin (2^q)) (c a : Fin (2^b)) (u v : Fin (2^w)) :
    run (arrangedWord q w b le A)
      (pairBasis (q+b) w (pairBasis q b (i,c),u))
      (pairBasis (q+b) w (pairBasis q b (j,a),v)) =
    if c = a then run A (pairBasis q w (i,u)) (pairBasis q w (j,v)) else 0 := by
  change run _ (swapCoord q w b i c u) (swapCoord q w b j a v) = _
  rw [← packed_basis,← packed_basis,arrangedWord,run_append,run_append,
    ← Matrix.mul_assoc,swapWord,swap_both,paddedWord,run_cast,
    swap_address q w b le,swap_address q w b le,run_pad_entry]
  simp only [(roll_injective w b le).eq_iff]

private theorem mask_flip (c a : Fin (2^b)) : c = addBits mask a ↔ a = addBits mask c := by
  constructor
  · rintro rfl
    exact (add_twice mask a).symm
  · rintro rfl
    exact (add_twice mask c).symm

private theorem mask_row (i : Fin (2^q)) (c : Fin (2^b)) (u : Fin (2^w))
    (x : Fin (2^(q+b+w))) :
    run (padWord w (write (q+b) q (List.ofFn mask)))
      (pairBasis (q+b) w (pairBasis q b (i,c),u)) x =
    if x = pairBasis (q+b) w (pairBasis q b (i,addBits mask c),u) then 1 else 0 := by
  obtain ⟨⟨y,v⟩,rfl⟩ := (pairBasis (q+b) w).surjective x
  obtain ⟨⟨j,a⟩,rfl⟩ := (pairBasis q b).surjective y
  rw [run_pad_entry,write_suffix,addMatrix,add_suffix]
  simp only [(pairBasis q b).injective.eq_iff,(pairBasis (q+b) w).injective.eq_iff,
    Prod.mk.injEq,mask_flip b mask c a,eq_comm (a := j) (b := i),eq_comm (a := v) (b := u)]
  by_cases same : u = v <;> simp [same]

/-- No initialization is needed here. Both the incoming and outgoing
log and temporary coordinates are arbitrary. -/
theorem logged_entry (i j : Fin (2^q)) (c a : Fin (2^b)) (u v : Fin (2^w)) :
    run (loggedWord q w b le A mask)
      (pairBasis (q+b) w (pairBasis q b (i,c),u))
      (pairBasis (q+b) w (pairBasis q b (j,a),v)) =
    if c = addBits mask a then run A (pairBasis q w (i,u)) (pairBasis q w (j,v)) else 0 := by
  rw [loggedWord,run_append,Matrix.mul_apply]
  simp only [mask_row,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [arranged_entry]
  have same : addBits mask c = a ↔ c = addBits mask a :=
    eq_comm.trans (mask_flip b mask a c)
  simp only [same]

end OwfCommit.FreshAncilla
