import OwfCommit.Arguments.Verification.NetLayout
import OwfCommit.Arguments.Reduction.NPFixedPoint

/-! At the fixed point each block satisfies its template equations.
Reading the last wire of each block gives a consistent network evaluation. -/
namespace OwfCommit.VerifierNetwork

open _root_.OwfCommit.Sat (Assignment)

variable {κ ρ : Type} {f : Rule κ ρ} (T : Template f) (N : Network κ ρ)

theorem loc_le {i j : ℕ} (hi : i ≤ N.last) (hj : j ≤ T.last) :
    loc T N i j ≤ size T N := by
  rw [size_eq]
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _) hj

theorem gate_loc (i : ℕ) {j : ℕ} (hj : j ≤ T.last) : gate T N (loc T N i j) = i := by
  unfold gate loc
  rw [Nat.add_assoc,Nat.add_sub_cancel_left,Nat.mul_comm,Nat.mul_add_div (Nat.succ_pos _),
    Nat.div_eq_of_lt (Nat.lt_succ_of_le hj),Nat.add_zero]

theorem slot_loc (i : ℕ) {j : ℕ} (hj : j ≤ T.last) : slot T N (loc T N i j) = j := by
  unfold slot loc
  rw [Nat.add_assoc,Nat.add_sub_cancel_left,Nat.mul_comm,Nat.mul_add_mod,
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le hj)]

theorem wire_output (i : ℕ) : wire T N (N.width+i) = loc T N i T.last := by
  rw [wire,ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)),Nat.add_sub_cancel_left]

variable (s : Assignment (size T N))

private def value (z : ℕ) : Bool :=
  CircuitNP.run (circuit T N) s ⟨min z (size T N),Nat.lt_succ_of_le (min_le_right ..)⟩

private theorem value_fin (t : Fin (size T N+1)) :
    value T N s t.val = CircuitNP.run (circuit T N) s t := by
  apply congrArg (CircuitNP.run (circuit T N) s)
  exact Fin.ext (min_eq_left (Nat.le_of_lt_succ t.isLt))

private theorem eval_wire (t : Fin (size T N+1)) (h : N.width ≤ t.val) :
    let i := gate T N t.val
    let j := slot T N t.val
    let k := N.kind i
    value T N s t.val = if T.nand k j then
      !(value T N s (addr T N i (T.left k j)) && value T N s (addr T N i (T.right k j)))
      else T.bit k j := by
  have fixed := (congrFun (CircuitNP.run_fixed (circuit T N) s) t).symm
  change (circuit T N).width ≤ t.val at h
  rw [CircuitNP.step,ite_eq_right (Nat.not_lt.mpr h)] at fixed
  dsimp only
  rw [value_fin]
  exact fixed

private theorem read_addr (i : ℕ) (a : Source ρ) :
    read (fun p => value T N s (wire T N (N.port i p)))
      (fun j => value T N s (loc T N i j)) a = value T N s (addr T N i a) := by
  cases a <;> rfl

private theorem consistent : Consistent f N (fun z => value T N s (wire T N z)) := by
  intro i hi
  dsimp only
  rw [wire_output]
  apply T.valid (N.kind i) (fun p => value T N s (wire T N (N.port i p)))
    (fun j => value T N s (loc T N i j))
  intro j hj
  rw [read_addr,read_addr]
  have low : N.width ≤ loc T N i j := by unfold loc; omega
  have eq := eval_wire T N s ⟨loc T N i j,Nat.lt_succ_of_le (loc_le T N hi hj)⟩ low
  simpa only [gate_loc T N i hj,slot_loc T N i hj] using eq

theorem correct :
    ∃ a : ℕ → Bool, Consistent f N a ∧
      (∀ i : Fin (size T N + 1), i.val < N.width → a i.val = s i) ∧
      CircuitNP.accepts (circuit T N) s = a (N.width + N.last) := by
  refine ⟨fun z => value T N s (wire T N z),consistent T N s,?_,?_⟩
  · intro i hi
    dsimp only
    rw [wire,ite_eq_left hi,value_fin]
    exact CircuitNP.input_wire (circuit T N) s (size T N+1) i hi
  · dsimp only
    rw [wire_output,← size_eq]
    exact (value_fin T N s (Fin.last (size T N))).symm

theorem realize (N : Message → Network κ ρ)
    (h : CircuitNP.Uniform (fun x => size T (N x)) (fun x => circuit T (N x))) :
    Nonempty (Realization f N) :=
  ⟨⟨fun x => size T (N x),fun x => circuit T (N x),h,fun _ => rfl,
    fun x => correct T (N x)⟩⟩

end OwfCommit.VerifierNetwork
