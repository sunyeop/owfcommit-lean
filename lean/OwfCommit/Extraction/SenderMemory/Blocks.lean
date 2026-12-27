import OwfCommit.Extraction.SenderMemory.Reflect

/-! Pull a diagonal effect through a word whose coherent action is
known on a clean suffix. Summation only discards the read-word wires. -/
namespace OwfCommit.SenderMemoryBlocks
open FiniteGateSet SimulatorCost Matrix
open SenderMemoryReflect (embed index)
open SenderMemoryCast (asWord)
open MeasuredProgramLocal (block)
open SharedOpening (Word)
open VerifierInputWalk (Steps)
open CHVStartupWirePadding (pairBasis pairBasis_apply)
open PhaseProbeLoad (blank)
open CoherentSimulationPad (zeros unzero)
open MeasuredProgramPlan (eval)
open EdgeDephasing (selectionProjector)
open PhysicalReadout (system)
open private OwfCommit.NativeResponseSectors.multiply_insert OwfCommit.NativeResponseSectors.insert_mul_entry
  OwfCommit.NativeResponseSectors.insert_mul_outside from OwfCommit.Extraction.NativeResponseSectors
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

local notation "ins" => ProverResponseLaw.insert

variable {p q t : ℕ}

def word (p q t : ℕ) (g : Steps (p+q+t)) := asWord p (q+t) (Nat.add_assoc p q t) g

theorem merged (x : Bits p) (a : Bits q) (y : Bits t) :
    pairBasis (p+q) t (index p q (finProdFinEquiv (basis _ x,basis _ a)),basis _ y) =
      basis _ (Fin.append (Fin.append x a) y) := by
  simp [index]

theorem merged_zero (x : Bits p) (a : Bits q) :
    embed p q t (finProdFinEquiv (basis _ x,basis _ a)) =
      basis _ (blank (Fin.append x a) t) := by
  change pairBasis _ _ (_,0) = _
  simp [index,blank,unzero]
  rfl

variable (g : Steps (p+q+t)) (U : Operator (2^p * 2^q))
    (ok : run g * ins (embed p q t) = ins (embed p q t) * U)

include ok in
theorem entry (x y : Bits p) (a : Bits q) (z : Bits t) :
    block (word p q t g) (Fin.append a z) (basis _ y) (basis _ x) =
      if basis _ z = 0 then
        U (finProdFinEquiv (basis _ y,basis _ a)) (finProdFinEquiv (basis _ x,0)) else 0 := by
  let i := finProdFinEquiv (basis _ y,basis _ a)
  let j : Fin (2^p * 2^q) := finProdFinEquiv (basis _ x,0)
  let zz := fun _ : Fin q => false
  have input : List.ofFn (blank (Fin.append x zz) t) = List.ofFn x ++ List.replicate (q+t) false := by
    simp [blank,zz,List.ofFn_fin_append,List.ofFn_const]
  refine (SenderMemoryCast.read (Nat.add_assoc p q t) g x y (Fin.append a z)
    _ _ input (SenderMemoryCast.append y a z)).trans ?_
  rw [← merged_zero,← merged]
  have nil : basis q zz = 0 := by rw [← Equiv.eq_symm_apply]; exact (unzero _).symm
  rw [nil,← OwfCommit.NativeResponseSectors.multiply_insert (run g) (embed p q t)
    (pairBasis (p+q) t (index p q i,basis t z)) j,ok]
  by_cases h : basis _ z = 0
  · rw [ite_eq_left h,h]
    exact OwfCommit.NativeResponseSectors.insert_mul_entry U (embed p q t) i j
  · rw [ite_eq_right h]
    apply OwfCommit.NativeResponseSectors.insert_mul_outside
    rintro ⟨l,e⟩
    exact h (congrArg Prod.snd ((pairBasis _ _).injective e.symm))

def parts (q t : ℕ) : Fin (2^q) × Fin (2^t) ≃ Bits (q+t) :=
  (Equiv.prodCongr (basis q).symm (basis t).symm).trans (Fin.appendEquiv q t)

include ok in
theorem coefficient (i : Fin (2^q)) (j : Fin (2^t)) (a b : Fin (2^p)) :
    block (word p q t g) (parts q t (i,j)) a b =
      if j = 0 then U (finProdFinEquiv (a,i)) (finProdFinEquiv (b,0)) else 0 := by
  simpa only [Equiv.apply_symm_apply] using!
    entry g U ok ((basis _).symm b) ((basis _).symm a) ((basis _).symm i) ((basis _).symm j)

theorem effect_entry {m d : ℕ} (V : Matrix (Fin d) (Fin m) ℂ) (f : Fin d → Bool) (i j : Fin m) :
    (Vᴴ * selectionProjector f * V) i j =
      ∑ l, star (V l i) * (if f l then 1 else 0) * V l j := by
  rw [Matrix.mul_apply]
  simp only [selectionProjector,Matrix.mul_diagonal,Matrix.conjTranspose_apply]

include ok in
theorem pull (k : ℕ) (size : q+t ≤ k) (f : Fin (2^p) → Bool)
    (init : Fin (2^p) ↪ Fin (2^p * 2^q)) (zero : ∀ i, init i = finProdFinEquiv (i,0)) :
    eval (MeasuredProgramLocal.action k (word p q t g) (fun _ => ())) 1 []
      (fun _ => selectionProjector f) =
      (U * ins init)ᴴ * selectionProjector (f ∘ system) * (U * ins init) := by
  rw [MeasuredProgramLocal.apply _ _ _ size]
  change (∑ b : Bits (q+t), (block (word p q t g) b)ᴴ * selectionProjector f *
    block (word p q t g) b) = _
  rw [← Equiv.sum_comp (parts q t),Fintype.sum_prod_type]
  ext a b : 1
  have reindex (g : Fin (2^p * 2^q) → ℂ) :
      (∑ i, g i) = ∑ j : Fin (2^q), ∑ i : Fin (2^p), g (finProdFinEquiv (i,j)) := by
    rw [← Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type,Finset.sum_comm]
  simp only [Matrix.sum_apply,effect_entry,coefficient g U ok,
    OwfCommit.NativeResponseSectors.multiply_insert,zero]
  rw [reindex]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single_of_mem (0 : Fin (2^t)) (Finset.mem_univ _)]
  · simp [system]
  · intro j _ h; simp [h]
end
end OwfCommit.SenderMemoryBlocks
