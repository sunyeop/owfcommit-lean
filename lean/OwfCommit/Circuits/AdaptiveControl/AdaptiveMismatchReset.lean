import OwfCommit.Circuits.AdaptiveControl.AdaptiveVerifierTree
import OwfCommit.Extraction.CHV.StartupWirePadding
import OwfCommit.Opening.OpeningNativeCanonical

/-! On a mismatched challenge, transfer the retained memory to a fresh
record and leave the memory at zero. Each bit pair uses two CNOT gates. -/
namespace OwfCommit.AdaptiveMismatchReset
open ClassicalInteraction Matrix SimulatorCost FiniteGateSet SZKPhaseToggle FiniteFlagPhase
open CHVStartupWirePadding (pairBasis pairBasis_apply)
set_option quotPrecheck false

private def src {p : ℕ} (i : Fin p) := Fin.castAdd p i
private def dst {p : ℕ} (i : Fin p) := Fin.natAdd p i

private theorem apart {p : ℕ} (i j : Fin p) : src i ≠ dst j := by
  intro eq
  have := congrArg Fin.val eq
  change i.val = p+j.val at this
  omega

private def pair {p : ℕ} (i : Fin p) : List (Toggle (Fin (p+p))) :=
  [cxToggle (src i) (dst i) (apart i i), cxToggle (dst i) (src i) (apart i i).symm]

private def moves {p : ℕ} (indices : List (Fin p)) : List (Toggle (Fin (p+p))) := indices.flatMap pair

private theorem pair_at {p : ℕ} (i : Fin p) (s : Bits (p+p)) :
    execute (pair i) s (src i) = s (dst i) ∧
    execute (pair i) s (dst i) = xor (s (dst i)) (s (src i)) := by
  cases ha : s (src i) <;> cases hb : s (dst i) <;>
    simp [pair, execute, Toggle.apply, cxToggle, update, ha, hb, apart, (apart i i).symm]

private theorem pair_outside {p : ℕ} (i : Fin p) (s : Bits (p+p)) (j : Fin (p+p))
    (ha : j ≠ src i) (hb : j ≠ dst i) : execute (pair i) s j = s j := by
  simp [pair,execute,Toggle.apply,cxToggle,update,ha,hb]

private theorem moves_at {p : ℕ} (indices : List (Fin p)) (distinct : indices.Nodup)
    (s : Bits (p+p)) (i : Fin p) :
    (execute (moves indices) s (src i),execute (moves indices) s (dst i)) =
      if i ∈ indices then (s (dst i),xor (s (dst i)) (s (src i))) else (s (src i),s (dst i)) := by
  induction indices generalizing s with
  | nil => rfl
  | cons j rest ih =>
    change (execute (pair j ++ moves rest) s _,execute (pair j ++ moves rest) s _) = _
    simp only [execute_append,ih distinct.of_cons]
    by_cases same : i = j
    · subst j
      simp [(List.nodup_cons.mp distinct).1,pair_at]
    · have left : src i ≠ src j := fun eq => same (Fin.ext (congrArg (fun t : Fin (p+p) => t.val) eq))
      have right : dst i ≠ dst j := fun eq => same (Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq)))
      simp [same,pair_outside j s _ left (apart i j),pair_outside j s _ (apart j i).symm right]

def word (p : ℕ) : WireWord (p+p) := reversibleWord (moves (List.finRange p))

@[simp] theorem word_length (p : ℕ) : (word p).length = 2*p := by
  simp [word,reversibleWord,moves,pair,List.length_flatMap,Nat.mul_comm]

private theorem move_blank (p : ℕ) (x : Bits p) :
    execute (moves (List.finRange p)) (Fin.append x (fun _ => false)) =
      Fin.append (fun _ => false) x := by
  funext k
  have atPair (i : Fin p) := moves_at (List.finRange p) (List.nodup_finRange p)
    (Fin.append x (fun _ => false)) i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · simpa only [src,dst,List.mem_finRange,ite_true,Fin.append_left,Fin.append_right] using congrArg Prod.fst (atPair i)
  · simpa only [src,dst,List.mem_finRange,ite_true,Fin.append_left,Fin.append_right,Bool.false_xor] using congrArg Prod.snd (atPair i)

open private OwfCommit.FiniteFlagPhase.execPerm_apply from OwfCommit.Binding.FiniteFlagPhase
open private OwfCommit.OpeningNativeCanonical.basis_zero from OwfCommit.Opening.OpeningNativeCanonical
noncomputable section
open scoped Classical

/-- This is a matrix-entry identity on the initialized subspace.
The output record keeps the original basis label. -/
theorem entry (p : ℕ) (a k x : Fin (2^p)) :
    run (word p) (pairBasis p p (a,k)) (pairBasis p p (x,0)) =
      if (a,k) = (0,x) then 1 else 0 := by
  have zeros : (basis p).symm 0 = (fun _ => false) := by
    apply (basis p).injective
    rw [Equiv.apply_symm_apply]
    exact (OwfCommit.OpeningNativeCanonical.basis_zero p).symm
  rw [word,reversibleWord_exact]
  simp only [SZKPhaseColumns.column,Equiv.permCongr_apply,pairBasis_apply,Equiv.symm_apply_apply,
    OwfCommit.FiniteFlagPhase.execPerm_apply,zeros,move_blank]
  have swapped : basis (p+p) (Fin.append (fun _ => false) ((basis p).symm x)) = pairBasis p p (0,x) := by
    rw [CHVStartupWirePadding.pairBasis_apply,zeros]
  rw [swapped,← CHVStartupWirePadding.pairBasis_apply]
  simp only [(pairBasis p p).injective.eq_iff]

/-- Use the low coordinates even when the dimension of the retained memory
is not a power of two. Unused record labels have zero amplitude. -/
def slice (d : ℕ) (k : Fin (2^Nat.clog 2 d)) : Operator d :=
  let p := Nat.clog 2 d
  let pad := Fin.castLE (Nat.le_pow_clog Nat.one_lt_two d)
  fun a x => run (word p) (pairBasis p p (pad a,k)) (pairBasis p p (pad x,0))

theorem slice_at {d : ℕ} (j : Fin d) :
    slice d (Fin.castLE (Nat.le_pow_clog Nat.one_lt_two d) j) =
      Matrix.single (⟨0,Nat.zero_lt_of_lt j.isLt⟩ : Fin d) j 1 := by
  ext a x : 1
  simp only [slice,entry,Matrix.single_apply]
  simp [Prod.ext_iff,Fin.ext_iff,eq_comm]

theorem slice_outside {d : ℕ} (k : Fin (2^Nat.clog 2 d)) (outside : d ≤ k.val) : slice d k = 0 := by
  ext a x : 1
  simp only [slice,entry]
  rw [ite_eq_right]
  · rfl
  · intro eq
    have := congrArg (fun t : Fin (2^Nat.clog 2 d) × Fin (2^Nat.clog 2 d) => t.2.val) eq
    change k.val = x.val at this
    omega

/-- Tracing out the fresh record gives exactly the failure call even on
inputs entangled with an external reference. -/
theorem failure_branch (d : ℕ) {r : ℕ} (ρ : JointOperator d r) :
    KrausEquality.referenceAction (slice d) ρ = (AdaptiveVerifierTree.failureCall d).apply () ρ := by
  change (∑ k : Fin (2^Nat.clog 2 d), extendReference d r (slice d k) * ρ * (extendReference d r (slice d k))ᴴ) = _
  simp only [AdaptiveVerifierTree.failureCall,AdaptivePath.Tree.apply,ite_true]
  symm
  apply Finset.sum_of_injOn (Fin.castLE (Nat.le_pow_clog Nat.one_lt_two d))
  · intro a _ b _ eq
    exact Fin.ext (congrArg (fun j : Fin (2^Nat.clog 2 d) => j.val) eq)
  · intro j _
    exact Finset.mem_univ _
  · intro k _ missing
    have outside : d ≤ k.val := by
      by_contra! small
      exact missing ⟨⟨k.val,small⟩,Finset.mem_univ _,Fin.ext rfl⟩
    simp [slice_outside k outside,extendReference]
  · intro j _
    rw [slice_at]

end
end OwfCommit.AdaptiveMismatchReset
