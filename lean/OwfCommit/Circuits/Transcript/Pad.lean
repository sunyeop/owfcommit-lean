import OwfCommit.Circuits.Transcript.PadDefs

/-!
# Exact history operators with an auxiliary record

An old gate or measurement acts on the original coordinates and
leaves every basis value of the auxiliary register intact. The final
unconditional word performs a reversible XOR on this register.
The identities concern the entire Kraus matrix on each history.
-/
namespace OwfCommit.TranscriptCircuit

open Matrix
open CircuitDefer (Program Op Source enabled projection start path advance)
open CHVStartupWirePadding (padWord run_pad pairBasis pairBasis_apply
  extendMatrix extendMatrix_entry)
open FiniteGateSet (basis)
open SimulatorCoinsInitWord (write write_cons)
open CircuitOracle (addBits add_bits add_twice addMatrix write_eq)
open SimulatorCost (run)
open scoped Classical

open private OwfCommit.CHVStartupWirePadding.extendMatrix_mul
  OwfCommit.CHVStartupWirePadding.extendMatrix_one from OwfCommit.Extraction.CHV.StartupWirePadding

noncomputable section
set_option maxHeartbeats 760000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2400

variable {q s : ℕ} (b : ℕ) (A : Program q s) (mask : Bits b)

private theorem extend_zero (q b : ℕ) :
    extendMatrix (q := q) (s := b) 0 = 0 := by
  ext a c : 1
  obtain ⟨⟨i,u⟩,rfl⟩ := (pairBasis q b).surjective a
  obtain ⟨⟨j,v⟩,rfl⟩ := (pairBasis q b).surjective c
  rw [extendMatrix_entry]
  simp

theorem projection_pad (w : Fin q) (x : Bool) :
    projection (Fin.castAdd b w) x = extendMatrix (s := b) (projection w x) := by
  ext a c : 1
  obtain ⟨⟨i,u⟩,rfl⟩ := (pairBasis q b).surjective a
  obtain ⟨⟨j,v⟩,rfl⟩ := (pairBasis q b).surjective c
  rw [extendMatrix_entry,projection,projection,Matrix.diagonal_apply,Matrix.diagonal_apply]
  simp only [(pairBasis q b).injective.eq_iff,Prod.mk.injEq]
  simp only [pairBasis_apply,Equiv.symm_apply_apply,Fin.append_left]
  by_cases e : u = v <;> simp [e]

theorem previous_pad (a : Op q s) (h : Bits s) : (padOp b a).previous h = a.previous h := by
  cases a with
  | gates g w => rfl
  | save j src => cases src <;> rfl

theorem kraus_pad (a : Op q s) (h : Bits s) :
    (padOp b a).kraus h = extendMatrix (s := b) (a.kraus h) := by
  cases a with
  | gates g w =>
    have eq : enabled h g (padWord b w) = padWord b (enabled h g w) := by
      unfold enabled
      split <;> rfl
    rw [padOp,Op.kraus,Op.kraus,eq,run_pad]
  | save j src =>
    cases src with
    | measure i => exact projection_pad b i (h j)
    | nand u v hu hv =>
      simp only [padOp,Op.kraus,Source.effect]
      split
      · exact (OwfCommit.CHVStartupWirePadding.extendMatrix_one q b).symm
      · exact (extend_zero q b).symm

theorem path_snoc (a : Op q s) (h : Bits s) :
    path (A ++ [a]) h = a.kraus h * path A (a.previous h) := by
  rw [path,List.foldl_append]
  rfl

theorem path_pad_matrix (h : Bits s) :
    path (pad b A) h = extendMatrix (s := b) (path A h) := by
  induction A using List.reverseRecOn generalizing h with
  | nil =>
    simp only [pad,List.map_nil,path,List.foldl_nil,start]
    split
    · exact (OwfCommit.CHVStartupWirePadding.extendMatrix_one q b).symm
    · exact (extend_zero q b).symm
  | append_singleton A a ih =>
    rw [show pad b (A ++ [a]) = pad b A ++ [padOp b a] by simp [pad],
      path_snoc,path_snoc,previous_pad,kraus_pad,ih,
      OwfCommit.CHVStartupWirePadding.extendMatrix_mul]

theorem path_pad (h : Bits s) (i j : Fin (2^q)) (c a : Fin (2^b)) :
    path (pad b A) h (pairBasis q b (i,c)) (pairBasis q b (j,a)) =
      if c = a then path A h i j else 0 := by
  rw [path_pad_matrix,extendMatrix_entry]

private theorem skip_zero (n k m : ℕ) (w : Message) :
    write n k (List.replicate m false ++ w) = write n (k+m) w := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    simp only [List.replicate_succ,List.cons_append,write_cons,Bool.false_eq_true,
      ite_false,List.nil_append,ih]
    rw [show k+1+m = k+(m+1) by omega]

def suffixMask (q : ℕ) {b : ℕ} (mask : Bits b) : Bits (q+b) :=
  Fin.append (fun _ : Fin q => false) mask

theorem write_suffix (q : ℕ) :
    run (write (q+b) q (List.ofFn mask)) = addMatrix (suffixMask q mask) := by
  rw [← write_eq,suffixMask,List.ofFn_fin_append,List.ofFn_const,skip_zero,Nat.zero_add]

theorem add_suffix (i : Fin (2^q)) (a : Fin (2^b)) :
    addBits (suffixMask q mask) (pairBasis q b (i,a)) =
      pairBasis q b (i,addBits mask a) := by
  obtain ⟨u,rfl⟩ := (basis b).surjective a
  simp only [pairBasis_apply,Equiv.symm_apply_apply,add_bits,suffixMask]
  apply congrArg (basis (q+b))
  funext j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · simp only [Fin.append_left,Bool.xor_false]
  · simp only [Fin.append_right]

private theorem swap {d : ℕ} (z : Bits d) (i j : Fin (2^d)) :
    i = addBits z j ↔ j = addBits z i := by
  constructor
  · rintro rfl
    exact (add_twice z j).symm
  · rintro rfl
    exact (add_twice z i).symm

/-- No validity assumption is needed for this identity of recursively
defined matrices. The separate validity lemma ensures that these are
the Kraus operators of the implemented adaptive instrument. -/
theorem path_log (h : Bits s) (i j : Fin (2^q)) (c a : Fin (2^b)) :
    path (log b A mask) h (pairBasis q b (i,c)) (pairBasis q b (j,a)) =
      if c = addBits mask a then path A h i j else 0 := by
  rw [log,path_snoc]
  change (run (write (q+b) q (List.ofFn mask)) * path (pad b A) h)
      (pairBasis q b (i,c)) (pairBasis q b (j,a)) = _
  rw [write_suffix,Matrix.mul_apply]
  simp only [addMatrix,swap (suffixMask q mask) (pairBasis q b (i,c)),add_suffix,
    ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [path_pad]
  have same : addBits mask c = a ↔ c = addBits mask a :=
    eq_comm.trans (swap mask a c)
  simp only [same]

end
end OwfCommit.TranscriptCircuit
