import OwfCommit.Recording.TrialWires.Valid

/-! Consume a coherent Kraus record as an ordinary single measured
word with no persistent register beyond the private sender wires. -/
namespace OwfCommit.TrialWireBare

open ClassicalInteraction Matrix SimulatorCost MeasuredProgramPlan RepairOperation TrialSubspace
open FiniteGateSet
open OpeningControlledGate (Word)
open TrialWireNested (Tag)
open TrialWireLayout (Recorded)
open MeasuredProgramLocal (block action)
open CoherentSimulationPad (zeros port port_basis port_inj slice memory)
open CanonicalFlagCoordinates (basis_append_val)
open ProverResponseLaw (insert)
open scoped Classical

open private OwfCommit.GateStreamPaddingObservation.run_cast from OwfCommit.Circuits.Gates.GateStreamPaddingObservation

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {p d k m : ℕ} {Y : Type} [Fintype Y]
    (E : Instrument Y d) (dim : 2^p = d) (u : Tag E k) (A : Word (p+k))

theorem eqDim (k : ℕ) (dim : 2^p = d) : 2^(p+k) = d*2^k := by rw [pow_add,dim]

abbrev word (dim : 2^p = d) (A : Word (p+k)) : SharedOpening.Word d d where
  env := k
  blank := ⟨fun i => finProdFinEquiv (i,0),by
    intro i j e
    exact congrArg Prod.fst (finProdFinEquiv.injective e)⟩
  gates := (eqDim k dim ▸ A)

theorem small (space : k ≤ m) (time : A.length ≤ m) : Short m (word dim A) := by
  have len {a b : ℕ} (e : a = b) (x : List (Step gates a)) :
      (e ▸ x : List (Step gates b)).length = x.length := by subst b; rfl
  exact ⟨fun _ => rfl,space,(len (eqDim k dim) A).trans_le time⟩

private theorem pair (x : Fin d) (b : Bits k) :
    Fin.cast (eqDim k dim) (port dim b x) = finProdFinEquiv (x,basis k b) := by
  apply Fin.ext
  rw [Fin.val_cast,port_basis,basis_append_val,memory,Equiv.apply_symm_apply]
  change x.val*2^k + (basis k b).val = (basis k b).val + 2^k*x.val
  ring

private theorem raw (v : Bits k) (x y : Fin d) :
    block (word dim A) v x y = (run A * insert (port dim (zeros k))) (port dim v x) y := by
  change slice (word dim A) (basis k v) x y = _
  rw [slice,AdaptiveVerifierBranch.wordKraus_entry]
  change run (eqDim k dim ▸ A : List (Step gates (d*2^k)))
    (finProdFinEquiv (x,basis k v)) (finProdFinEquiv (y,0)) = _
  have init := pair dim y (zeros k)
  rw [CoherentSimulationPad.zero] at init
  rw [← pair dim,← init,OwfCommit.GateStreamPaddingObservation.run_cast]
  simp [Matrix.mul_apply,ProverResponseLaw.insert,mul_ite]

variable (recE : Recorded E dim u A)
include recE

theorem blocks (v : Bits k) :
    block (word dim A) v = ∑ z : Σ y, Fin (E.rank y),
      if v = u z then E.kraus z.1 z.2 else 0 := by
  ext x y : 1
  rw [raw,Fintype.sum_sigma]
  unfold Recorded at recE
  rw [recE]
  have same (a b : Bits k) (i j : Fin d) :
      port dim a i = port dim b j ↔ a=b ∧ i=j :=
    ⟨port_inj,by rintro ⟨rfl,rfl⟩; rfl⟩
  simp only [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun a _ => ?_
  by_cases eq : v = u ⟨z,a⟩ <;>
    simp [Matrix.mul_apply,ProverResponseLaw.insert,same,eq,ite_mul]

theorem eval_bare (space : k ≤ m) (post : Bits k → Y)
    (inverse : ∀ z, post (u z) = z.1) (B : Y → Operator d) :
    eval (action m (word dim A) post) 1 [] B = ipull E B := by
  rw [MeasuredProgramLocal.apply m (word dim A) post space,
    ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map u)),Finset.sum_map]
  · rw [Fintype.sum_sigma]
    unfold ipull
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ => ?_
    have h : block (word dim A) (u ⟨y,a⟩) = E.kraus y a := by
      rw [blocks E dim u A recE]
      simp only [u.injective.eq_iff,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    rw [h,inverse]
  · intro b _ hb
    have off (z : Σ y, Fin (E.rank y)) : b ≠ u z :=
      fun eq => hb (Finset.mem_map.mpr ⟨z,Finset.mem_univ _,eq.symm⟩)
    rw [blocks E dim u A recE]
    simp [off]

theorem decoded (space : k ≤ m) (time : A.length ≤ m) (post : Bits k → Y)
    (inverse : ∀ z, post (u z) = z.1) :
    ∃ P : Run Y d m 1, Exact (Function.Embedding.refl _) P.plan 1 E := by
  refine ⟨step (word dim A) (small dim A space time) post,?_⟩
  intro B
  exact eval_bare E dim u A recE space post inverse B

theorem exact [Nonempty Y] (space : k ≤ m) (time : A.length ≤ m) :
    ∃ P : Run Y d m 1, Exact (Function.Embedding.refl _) P.plan 1 E := by
  let post : Bits k → Y := fun b =>
    if h : b ∈ Set.range u then h.choose.1 else Classical.arbitrary Y
  refine decoded E dim u A recE space time post ?_
  intro z
  have h : u z ∈ Set.range u := ⟨z,rfl⟩
  unfold post
  rw [dite_eq_left h,u.injective h.choose_spec]

end
end OwfCommit.TrialWireBare
