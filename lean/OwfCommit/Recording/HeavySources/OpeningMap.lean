import OwfCommit.Recording.HeavySources.PublicRecorder
import OwfCommit.Opening.OpeningRepresentation

/-! Discard the retained workspace from the ordinary opening test on each
physical history. The history label is an environment outcome, so multiple
retained histories can contribute to the same native history block. -/
namespace OwfCommit.HeavyOpeningMap

open Matrix OutputChannel
open scoped Classical ENNReal
noncomputable section

section Blocks

variable {I : Type} [Fintype I] {d : I → ℕ}

private abbrev Basis (d : I → ℕ) := Σ i, Fin (d i)

private def inject (i : I) : Matrix (Basis d) (Fin (d i)) ℂ :=
  fun a b => if a = ⟨i,b⟩ then 1 else 0

private theorem left_read {X : Type} (i : I) (M : Matrix (Basis d) X ℂ) (a : Fin (d i)) (x : X) :
    (((inject (d := d) i)ᴴ * M) : Matrix (Fin (d i)) X ℂ) a x = M ⟨i,a⟩ x := by
  simp [Matrix.mul_apply,Matrix.conjTranspose_apply,inject,apply_ite (star : ℂ → ℂ),ite_mul]

private theorem right_read {X : Type} (i : I) (M : Matrix X (Basis d) ℂ) (x : X) (a : Fin (d i)) :
    ((M * inject (d := d) i) : Matrix X (Fin (d i)) ℂ) x a = M x ⟨i,a⟩ := by
  simp [Matrix.mul_apply,inject,mul_ite]

private theorem inject_iso (i : I) :
    (inject (d := d) i)ᴴ * inject (d := d) i = (1 : Operator (d i)) := by
  ext a b : 1
  rw [left_read]
  simp [inject,Matrix.one_apply]

private def embed (i : I) (M : Operator (d i)) : Matrix (Basis d) (Basis d) ℂ :=
  inject i * M * (inject i)ᴴ

omit [Fintype I] in
private theorem embed_at (i : I) (M : Operator (d i)) (a b : Fin (d i)) :
    embed i M ⟨i,a⟩ ⟨i,b⟩ = M a b := by
  unfold embed
  rw [Matrix.mul_apply]
  have hrow (k : Fin (d i)) : ((inject (d := d) i * M) : Matrix (Basis d) (Fin (d i)) ℂ) ⟨i,a⟩ k = M a k := by
    simp [Matrix.mul_apply,inject,ite_mul]
  simp [hrow,Matrix.conjTranspose_apply,inject,apply_ite (star : ℂ → ℂ),mul_ite]

omit [Fintype I] in
private theorem embed_off (i : I) (M : Operator (d i)) (a b : Basis d)
    (h : a.1 ≠ i ∨ b.1 ≠ i) : embed i M a b = 0 := by
  rcases h with h | h
  · have zero (j : Fin (d i)) : inject (d := d) i a j = 0 := by
      simp [inject,show a ≠ ⟨i,j⟩ from fun e => h (congrArg Sigma.fst e)]
    simp [embed,Matrix.mul_apply,zero]
  · have zero (j : Fin (d i)) : inject (d := d) i b j = 0 := by
      simp [inject,show b ≠ ⟨i,j⟩ from fun e => h (congrArg Sigma.fst e)]
    simp [embed,Matrix.mul_apply,Matrix.conjTranspose_apply,zero]

private theorem restrict_diag [DecidableEq I] (i : I) (M : ∀ i, Operator (d i)) :
    (inject i)ᴴ * (blockDiagonal' M * inject i) = M i := by
  ext a b : 1
  simp only [left_read,right_read,blockDiagonal'_apply_eq]

private theorem sum_embed [DecidableEq I] (M : ∀ i, Operator (d i)) :
    ∑ i, embed i (M i) = blockDiagonal' M := by
  ext ⟨a,u⟩ ⟨b,v⟩ : 1
  rw [Matrix.sum_apply]
  by_cases h : a = b
  · subst b
    rw [Finset.sum_eq_single a,embed_at,blockDiagonal'_apply_eq]
    · intro i _ ne
      exact embed_off i (M i) ⟨a,u⟩ ⟨a,v⟩ (Or.inl (Ne.symm ne))
    · simp
  · rw [blockDiagonal'_apply_ne _ _ _ h]
    apply Finset.sum_eq_zero
    intro i _
    exact embed_off i (M i) ⟨a,u⟩ ⟨b,v⟩ (by
      by_cases e : a = i
      · subst i; exact Or.inr (Ne.symm h)
      · exact Or.inl e)

variable {J : Type} [Fintype J] {e : J → ℕ} (q : I → J)

private def weightMap (a : I → ℝ) (j : J) : ℝ :=
  ∑ i, if q i = j then a i else 0

omit [Fintype J] in
private theorem sum_scaled_route [DecidableEq I] [DecidableEq J] (a : I → ℝ) (M : ∀ j, Operator (e j)) :
    ∑ i, embed (q i) ((a i : ℂ) • M (q i)) =
      blockDiagonal' (fun j => (weightMap q a j : ℂ) • M j) := by
  ext ⟨j,u⟩ ⟨k,v⟩ : 1
  rw [Matrix.sum_apply]
  by_cases h : j = k
  · subst k
    rw [blockDiagonal'_apply_eq,Matrix.smul_apply,weightMap,Complex.ofReal_sum,smul_eq_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases eq : q i = j
    · subst j; simp [embed_at]
    · rw [embed_off (q i) _ ⟨j,u⟩ ⟨j,v⟩ (Or.inl (Ne.symm eq))]
      simp [eq]
  · rw [blockDiagonal'_apply_ne _ _ _ h]
    apply Finset.sum_eq_zero
    intro i _
    exact embed_off (q i) _ ⟨j,u⟩ ⟨k,v⟩ (by
      by_cases eq : j = q i
      · rw [← eq]; exact Or.inr (Ne.symm h)
      · exact Or.inl eq)

private def routed (i : I) (K : Matrix (Fin (e (q i))) (Fin (d i)) ℂ) :
    Matrix (Basis e) (Basis d) ℂ :=
  inject (q i) * K * (inject i)ᴴ

omit [Fintype I] in
private theorem routed_pull [DecidableEq J] (i : I) (K : Matrix (Fin (e (q i))) (Fin (d i)) ℂ)
    (M : ∀ j, Operator (e j)) :
    (routed q i K)ᴴ * blockDiagonal' M * routed q i K =
      embed i (Kᴴ * M (q i) * K) := by
  calc
    _ = embed i (Kᴴ * ((inject (q i))ᴴ * (blockDiagonal' M * inject (q i))) * K) := by
      simp only [routed,embed,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
    _ = _ := by rw [restrict_diag]

omit [Fintype J] in
private theorem routed_push [DecidableEq I] (i : I) (K : Matrix (Fin (e (q i))) (Fin (d i)) ℂ)
    (M : ∀ i, Operator (d i)) :
    routed q i K * blockDiagonal' M * (routed q i K)ᴴ =
      embed (q i) (K * M i * Kᴴ) := by
  calc
    _ = embed (q i) (K * ((inject i)ᴴ * (blockDiagonal' M * inject i)) * Kᴴ) := by
      simp only [routed,embed,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
    _ = _ := by rw [restrict_diag]

omit [Fintype I] [Fintype J] in
private theorem routed_at (i : I) (K : Matrix (Fin (e (q i))) (Fin (d i)) ℂ)
    (a : Fin (e (q i))) (b : Fin (d i)) :
    routed q i K ⟨q i,a⟩ ⟨i,b⟩ = K a b := by
  unfold routed
  rw [Matrix.mul_apply]
  have hrow (k : Fin (d i)) :
      ((inject (d := e) (q i) * K) : Matrix (Basis e) (Fin (d i)) ℂ) ⟨q i,a⟩ k = K a k := by
    simp [Matrix.mul_apply,inject,ite_mul]
  simp [hrow,Matrix.conjTranspose_apply,inject,apply_ite (star : ℂ → ℂ),mul_ite]

omit [Fintype I] [Fintype J] in
private theorem routed_off (i : I) (K : Matrix (Fin (e (q i))) (Fin (d i)) ℂ)
    (a : Basis e) (b : Basis d) (h : a.1 ≠ q i ∨ b.1 ≠ i) :
    routed q i K a b = 0 := by
  rcases h with h | h
  · have zero (j : Fin (e (q i))) : inject (d := e) (q i) a j = 0 := by
      simp [inject,show a ≠ ⟨q i,j⟩ from fun eq => h (congrArg Sigma.fst eq)]
    simp [routed,Matrix.mul_apply,zero]
  · have zero (j : Fin (d i)) : inject (d := d) i b j = 0 := by
      simp [inject,show b ≠ ⟨i,j⟩ from fun eq => h (congrArg Sigma.fst eq)]
    simp [routed,Matrix.mul_apply,Matrix.conjTranspose_apply,zero]

omit [Fintype I] in
private theorem embed_sum {K : Type} [Fintype K] (i : I) (M : K → Operator (d i)) :
    embed i (∑ k, M k) = ∑ k, embed i (M k) := by
  simp only [embed,Matrix.mul_sum,Matrix.sum_mul]

private theorem submatrix_sum {K X Y Z W : Type} [Fintype K] (M : K → Matrix X Y ℂ)
    (a : Z → X) (b : W → Y) :
    (∑ k, M k).submatrix a b = ∑ k, (M k).submatrix a b := by
  ext i j : 1
  simp [Matrix.sum_apply]

end Blocks

section Mixture

open private OwfCommit.OpeningMixture.coords from OwfCommit.Opening.OpeningMixture

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (S : I → OpeningTest) (T : J → OpeningTest) (q : I → J)
  (maps : ∀ i, OpeningRepresentation.Map (S i) (T (q i)))

private abbrev D (i : I) := (S i).dim
private abbrev E (j : J) := (T j).dim
private abbrev Path := Σ i, Fin (maps i).channel.rank

private def paths : Fin (Fintype.card (Path S T q maps)) ≃ Path S T q maps :=
  (Fintype.equivFin _).symm

private def K (p : Path S T q maps) : Matrix (Basis (E T)) (Basis (D S)) ℂ :=
  routed q p.1 ((maps p.1).channel.kraus p.2)

private theorem sum_pull (M : ∀ j, Operator (E T j)) :
    ∑ p, (K S T q maps p)ᴴ * blockDiagonal' M * K S T q maps p =
      blockDiagonal' (fun i => (maps i).channel.pullback (M (q i))) := by
  rw [Fintype.sum_sigma]
  simp_rw [K,routed_pull,← embed_sum]
  rw [sum_embed]
  rfl

omit [Fintype J] [DecidableEq J] in
private theorem sum_push (a : I → ℝ) (M : ∀ i, Operator (D S i)) :
    ∑ p, K S T q maps p * blockDiagonal' (fun i => (a i : ℂ) • M i) * (K S T q maps p)ᴴ =
      ∑ i, embed (q i) ((a i : ℂ) • (maps i).channel.apply (M i)) := by
  rw [Fintype.sum_sigma]
  simp_rw [K,routed_push,← embed_sum,Matrix.mul_smul,Matrix.smul_mul,← Finset.smul_sum]
  rfl

private abbrev mixtureChannel :
    Channel (Fintype.card (Basis (D S))) (Fintype.card (Basis (E T))) where
  rank := Fintype.card (Path S T q maps)
  kraus k := (K S T q maps (paths S T q maps k)).submatrix
    (OwfCommit.OpeningMixture.coords T) (OwfCommit.OpeningMixture.coords S)
  complete := by
    simp only [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]
    rw [← submatrix_sum]
    have transport := (paths S T q maps).sum_comp (fun p => (K S T q maps p)ᴴ * K S T q maps p)
    rw [transport]
    have oneT : blockDiagonal' (fun j => (1 : Operator (E T j))) = 1 := Matrix.blockDiagonal'_one
    have oneS : blockDiagonal' (fun i => (1 : Operator (D S i))) = 1 := Matrix.blockDiagonal'_one
    have total := sum_pull S T q maps (fun j => (1 : Operator (E T j)))
    simp only [oneT,oneS,Matrix.mul_one,Channel.pullback_one] at total
    rw [total,Matrix.submatrix_one_equiv]

private theorem mixture_labels (k : Fin (mixtureChannel S T q maps).rank)
    (x : Fin (Fintype.card (Basis (E T)))) (y : Fin (Fintype.card (Basis (D S))))
    (live : (mixtureChannel S T q maps).kraus k x y ≠ 0) :
    let a := OwfCommit.OpeningMixture.coords T x
    let b := OwfCommit.OpeningMixture.coords S y
    (T a.1).transcript a.2 = (S b.1).transcript b.2 ∧
    (T a.1).bit a.2 = (S b.1).bit b.2 ∧
    (T a.1).witness a.2 = (S b.1).witness b.2 := by
  dsimp only
  change K S T q maps (paths S T q maps k) (OwfCommit.OpeningMixture.coords T x)
    (OwfCommit.OpeningMixture.coords S y) ≠ 0 at live
  generalize paths S T q maps k = p at live
  generalize OwfCommit.OpeningMixture.coords T x = a at live ⊢
  generalize OwfCommit.OpeningMixture.coords S y = b at live ⊢
  rcases p with ⟨i,h⟩
  rcases a with ⟨j,a⟩
  rcases b with ⟨l,b⟩
  change routed (d := D S) (e := E T) q i ((maps i).channel.kraus h) ⟨j,a⟩ ⟨l,b⟩ ≠ 0 at live
  by_cases sameJ : j = q i
  · subst j
    by_cases sameI : l = i
    · subst l
      rw [routed_at] at live
      exact (maps i).labels h a b live
    · exact (live (routed_off (d := D S) (e := E T) q i _ ⟨q i,a⟩ ⟨l,b⟩ (Or.inr sameI))).elim
  · exact (live (routed_off (d := D S) (e := E T) q i _ ⟨j,a⟩ ⟨l,b⟩ (Or.inl sameJ))).elim

private theorem mixture_pull (M : ∀ j, Operator (E T j)) :
    (mixtureChannel S T q maps).pullback
        ((blockDiagonal' M).submatrix (OwfCommit.OpeningMixture.coords T) (OwfCommit.OpeningMixture.coords T)) =
      (blockDiagonal' (fun i => (maps i).channel.pullback (M (q i)))).submatrix
        (OwfCommit.OpeningMixture.coords S) (OwfCommit.OpeningMixture.coords S) := by
  simp only [Channel.pullback,mixtureChannel,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]
  rw [← submatrix_sum]
  have transport := (paths S T q maps).sum_comp (fun p => (K S T q maps p)ᴴ * blockDiagonal' M * K S T q maps p)
  rw [transport,sum_pull]
  rfl

private theorem mixture_push (a : I → ℝ) (M : ∀ i, Operator (D S i)) :
    (mixtureChannel S T q maps).apply
        ((blockDiagonal' (fun i => (a i : ℂ) • M i)).submatrix
          (OwfCommit.OpeningMixture.coords S) (OwfCommit.OpeningMixture.coords S)) =
      (∑ i, embed (q i) ((a i : ℂ) • (maps i).channel.apply (M i))).submatrix
        (OwfCommit.OpeningMixture.coords T) (OwfCommit.OpeningMixture.coords T) := by
  simp only [Channel.apply,mixtureChannel,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]
  rw [← submatrix_sum]
  have transport := (paths S T q maps).sum_comp
    (fun p => K S T q maps p * blockDiagonal' (fun i => (a i : ℂ) • M i) * (K S T q maps p)ᴴ)
  rw [transport,sum_push]
  rfl

private def mixtureMap (a : I → ℝ) (b : J → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (ma : ∑ i, a i ≤ 1) (mb : ∑ j, b j ≤ 1) (weights : b = weightMap q a) :
    OpeningRepresentation.Map (OpeningMixture.mix S a ha ma) (OpeningMixture.mix T b hb mb) where
  channel := mixtureChannel S T q maps
  labels := mixture_labels S T q maps
  prepared := by
    change (blockDiagonal' (fun j => (b j : ℂ) • (T j).state)).submatrix
      (OwfCommit.OpeningMixture.coords T) (OwfCommit.OpeningMixture.coords T) =
        (mixtureChannel S T q maps).apply ((blockDiagonal' (fun i => (a i : ℂ) • (S i).state)).submatrix
          (OwfCommit.OpeningMixture.coords S) (OwfCommit.OpeningMixture.coords S))
    rw [mixture_push,weights,← sum_scaled_route]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [(maps i).prepared]
  finalTest := by
    change (blockDiagonal' (fun i => (S i).effect)).submatrix
      (OwfCommit.OpeningMixture.coords S) (OwfCommit.OpeningMixture.coords S) =
        (mixtureChannel S T q maps).pullback ((blockDiagonal' (fun j => (T j).effect)).submatrix
          (OwfCommit.OpeningMixture.coords T) (OwfCommit.OpeningMixture.coords T))
    rw [mixture_pull]
    simp_rw [← (maps _).finalTest]

end Mixture

section Discard

open HeavyWorkspaceSender
open private OwfCommit.OutputChannel.discardKraus from OwfCommit.Quantum.OutputChannel

variable {d w : ℕ} (L : Layout d w)
private abbrev flatten := L.coordinates.trans finProdFinEquiv

private def discardLayout : Channel L.dim d where
  rank := w
  kraus j := ((discard d w).kraus j).submatrix (Equiv.refl (Fin d)) (flatten L)
  complete := by
    simp only [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]
    have total : (∑ j : Fin w, ((discard d w).kraus j)ᴴ * (discard d w).kraus j) = (1 : Operator (d*w)) :=
      (discard d w).complete
    rw [← submatrix_sum,total,Matrix.submatrix_one_equiv]

private theorem discard_kraus (j : Fin w) (i : Fin d) (a : Fin L.dim) :
    (discardLayout L).kraus j i a = if flatten L a = finProdFinEquiv (i,j) then 1 else 0 := rfl

private theorem discard_apply (ρ : Operator L.dim) : (discardLayout L).apply ρ = L.reduce ρ := by
  let σ := ρ.submatrix (flatten L).symm (flatten L).symm
  have lift : σ.submatrix (flatten L) (flatten L) = ρ := by
    ext i j : 1
    simp [σ,Matrix.submatrix_apply]
  rw [← lift]
  change (discardLayout L).apply (σ.submatrix (flatten L) (flatten L)) = L.reduce _
  simp only [Channel.apply,discardLayout,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]
  change (discard d w).apply σ = _
  ext i j : 1
  rw [discard_apply_entry]
  simp [Layout.reduce,σ,Matrix.submatrix_apply,flatten]

set_option backward.isDefEq.respectTransparency false in
private theorem discard_pull (E : Operator d) : (discardLayout L).pullback E = L.extend L E := by
  ext x y : 1
  obtain ⟨⟨a,s⟩,rfl⟩ := L.coordinates.symm.surjective x
  obtain ⟨⟨b,t⟩,rfl⟩ := L.coordinates.symm.surjective y
  rw [Layout.extend_entry]
  simp only [Channel.pullback,Matrix.sum_apply]
  have entry (j : Fin w) (i c : Fin d) (r : Fin w) :
      (discardLayout L).kraus j i (L.coordinates.symm (c,r)) = if c=i ∧ r=j then 1 else 0 := by
    rw [discard_kraus]
    change (if finProdFinEquiv (L.coordinates (L.coordinates.symm (c,r))) = finProdFinEquiv (i,j) then 1 else 0) = _
    simp
  have contribution (j : Fin w) :
      (((discardLayout L).kraus j)ᴴ * E * (discardLayout L).kraus j)
        (L.coordinates.symm (a,s)) (L.coordinates.symm (b,t)) =
          if s=j ∧ t=j then E a b else 0 := by
    by_cases hs : s=j <;> by_cases ht : t=j <;>
      simp [Matrix.mul_apply,Matrix.conjTranspose_apply,entry,hs,ht,
        apply_ite (star : ℂ → ℂ),ite_mul,mul_ite]
  simp_rw [contribution]
  by_cases h : s=t
  · subst t
    simp
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro j _
    exact ite_eq_right (fun s => h (s.1.trans s.2.symm))

end Discard

section Native

open NativeSenderOpening HeavyWorkspaceSender PrefixExecution

variable (C : Circuit) {w : ℕ} (memory : Layout C.memory w) (opening : Layout C.output w)
  (blank : Fin w) (P : BitProtocol) (n : ℕ) (live : Transcript → Bool)

local notation "C₊" => circuit C memory opening blank
local notation "reduce" => forget C memory opening blank P n

private def localMap (p : Position C₊ P n) :
    OpeningRepresentation.Map (localTest C₊ P n p) (localTest C P n (reduce p)) where
  channel := discardLayout opening
  labels := by
    intro j i a nz
    have coord : (flatten opening) a = finProdFinEquiv (i,j) := by
      by_contra bad
      apply nz
      exact (discard_kraus opening j i a).trans (ite_eq_right bad)
    have hi : (opening.coordinates a).1 = i := congrArg Prod.fst (finProdFinEquiv.injective coord)
    exact ⟨rfl,congrArg (C.bit p.transcript p.control) hi.symm,
      congrArg (C.witness p.transcript p.control) hi.symm⟩
  prepared := by
    change (C.prepare p.transcript p.control).apply (memory.reducedState p.state).density =
      (discardLayout opening).apply ((C₊.prepare p.transcript p.control).apply p.state.density)
    exact (prepare_reduce C memory opening blank p.transcript p.control p.state).symm.trans (discard_apply opening _).symm
  finalTest := by
    change readEffect (instrument opening (C.distinguish p.transcript p.control)) true =
      (discardLayout opening).pullback (readEffect (C.distinguish p.transcript p.control) true)
    exact (effect_extend opening (C.distinguish p.transcript p.control) true).trans (discard_pull opening _).symm

private def terminalMap (p : Option (Position C₊ P n)) :
    OpeningRepresentation.Map (endTest C₊ P n p) (endTest C P n (p.map reduce)) :=
  match p with
  | none => OpeningRepresentation.Map.identity _
  | some p => localMap C memory opening blank P n p

private theorem weights_map {X Y : Type} (μ : PMF X) {k l : ℕ} (e : Fin k ≃ μ.support)
    (f : X → Y) {ν : PMF Y} (law : ν = μ.map f) (v : Fin l ≃ ν.support)
    (q : Fin k → Fin l) (record : ∀ i, (v (q i)).val = f (e i).val) :
    ProverResponseLaw.prefixWeight ν v = weightMap q (ProverResponseLaw.prefixWeight μ e) := by
  subst ν
  funext j
  rw [ProverResponseLaw.prefixWeight,weightMap]
  have atom (y : Y) : ((μ.map f) y).toReal =
      ∑ i, if y = f (e i).val then (μ (e i).val).toReal else 0 := by
    rw [← PMF.bind_pure_comp,ProverResponseLaw.Sectors.bind_support μ e,ENNReal.toReal_sum]
    · apply Finset.sum_congr rfl
      intro i _
      by_cases h : y = f (e i).val <;> simp [Function.comp_apply,PMF.pure_apply,h]
    · exact fun i _ => ENNReal.mul_ne_top (μ.apply_ne_top _) (PMF.apply_ne_top _ _)
  rw [atom]
  apply Finset.sum_congr rfl
  intro i _
  have same : (v j).val = f (e i).val ↔ q i = j := by
      rw [← record]
      exact ⟨fun h => (v.injective (Subtype.ext h)).symm,fun h => by rw [h]⟩
  by_cases eq : q i = j <;> simp [same,eq,ProverResponseLaw.prefixWeight]

/-- Trace out the ordinary retained sender workspace and route each actual
terminal history to its native history. The channel preserves every public
opening label and both the prepared density and verifier effect. -/
def native :
    OpeningRepresentation.Map (NativeSenderOpening.test C₊ P n live) (NativeSenderOpening.test C P n live) := by
  let μ := NativeSenderOpening.run C₊ P n live
  let ν := NativeSenderOpening.run C P n live
  let e := NativeSenderOpening.index C₊ P n live
  let v := NativeSenderOpening.index C P n live
  let f := Option.map reduce
  have law : ν = μ.map f := (run_map C memory opening blank P n live (P.rounds n)).symm
  let q i := v.symm ⟨f (e i).val, by
    change f (e i).val ∈ ν.support
    rw [law]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨_,(e i).property,rfl⟩⟩
  have record (i) : (v (q i)).val = f (e i).val := by
    dsimp [q]
    rw [Equiv.apply_symm_apply]
  let M i := terminalMap C memory opening blank P n (e i).val
  have matchMap (i) : OpeningRepresentation.Map (endTest C₊ P n (e i).val) (endTest C P n (v (q i)).val) := by
    rw [record]
    exact M i
  unfold NativeSenderOpening.test
  exact mixtureMap (fun i => endTest C₊ P n (e i).val) (fun j => endTest C P n (v j).val) q matchMap
    (ProverResponseLaw.prefixWeight μ e) (ProverResponseLaw.prefixWeight ν v)
    (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)
    (ProverResponseLaw.prefixWeight_sum μ e).le (ProverResponseLaw.prefixWeight_sum ν v).le
    (weights_map μ e f law v q record)

end Native

section Composition

variable {d e g : ℕ} (A : Channel d e) (B : Channel e g)

private abbrev channelPath : Fin (A.rank * B.rank) ≃ Fin A.rank × Fin B.rank :=
  finProdFinEquiv.symm

private abbrev channelKraus (p : Fin A.rank × Fin B.rank) :=
  B.kraus p.2 * A.kraus p.1

private abbrev consecutive : Channel d g where
  rank := A.rank * B.rank
  kraus k := channelKraus A B (channelPath A B k)
  complete := by
    have transport := (channelPath A B).sum_comp (fun p => (channelKraus A B p)ᴴ * channelKraus A B p)
    rw [transport,Fintype.sum_prod_type]
    have part (j : Fin A.rank) :
        (∑ k : Fin B.rank, (channelKraus A B (j,k))ᴴ * channelKraus A B (j,k)) =
          (A.kraus j)ᴴ * A.kraus j := by
      calc
        _ = (A.kraus j)ᴴ * (∑ k, (B.kraus k)ᴴ * B.kraus k) * A.kraus j := by
          simp only [channelKraus,Matrix.mul_sum,Matrix.sum_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc]
        _ = _ := by rw [B.complete,Matrix.mul_one]
    simp only [part,A.complete]

private theorem consecutive_apply (ρ : Operator d) :
    (consecutive A B).apply ρ = B.apply (A.apply ρ) := by
  change (∑ k : Fin (A.rank*B.rank), channelKraus A B (channelPath A B k) * ρ *
    (channelKraus A B (channelPath A B k))ᴴ) = _
  have transport := (channelPath A B).sum_comp (fun p => channelKraus A B p * ρ * (channelKraus A B p)ᴴ)
  rw [transport,Fintype.sum_prod_type_right' (fun j k => channelKraus A B (j,k) * ρ * (channelKraus A B (j,k))ᴴ)]
  simp only [Channel.apply,channelKraus,Matrix.mul_sum,Matrix.sum_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc]

private theorem consecutive_pull (M : Operator g) :
    (consecutive A B).pullback M = A.pullback (B.pullback M) := by
  change (∑ k : Fin (A.rank*B.rank), (channelKraus A B (channelPath A B k))ᴴ * M *
    channelKraus A B (channelPath A B k)) = _
  have transport := (channelPath A B).sum_comp (fun p => (channelKraus A B p)ᴴ * M * channelKraus A B p)
  rw [transport,Fintype.sum_prod_type]
  simp only [Channel.pullback,channelKraus,Matrix.mul_sum,Matrix.sum_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc]

/-- Compose two physical changes of opening representation. -/
def compose {S T U : OpeningTest} (A : OpeningRepresentation.Map S T)
    (B : OpeningRepresentation.Map T U) : OpeningRepresentation.Map S U where
  channel := consecutive A.channel B.channel
  prepared := B.prepared.trans ((congrArg (B.channel.apply) A.prepared).trans (consecutive_apply _ _ _).symm)
  finalTest := A.finalTest.trans ((congrArg (A.channel.pullback) B.finalTest).trans (consecutive_pull _ _ _).symm)
  labels := by
    intro k i a live
    let p := channelPath A.channel B.channel k
    change (B.channel.kraus p.2 * A.channel.kraus p.1 : Matrix (Fin U.dim) (Fin S.dim) ℂ) i a ≠ 0 at live
    rw [Matrix.mul_apply] at live
    by_contra absent
    apply live
    apply Finset.sum_eq_zero
    intro j _
    by_cases left : B.channel.kraus p.2 i j = 0
    · rw [left,zero_mul]
    by_cases right : A.channel.kraus p.1 j a = 0
    · rw [right,mul_zero]
    obtain ⟨t,b,w⟩ := B.labels p.2 i j left
    obtain ⟨t',b',w'⟩ := A.labels p.1 j a right
    exact (absent ⟨t.trans t',b.trans b',w.trans w'⟩).elim

end Composition

section Public

open ClassicalInteraction NativeSenderOpening RecorderInstrument PublicHashKey HeavyWorkspaceSender
open private OwfCommit.HeavyPublicRecorder.anchor OwfCommit.HeavyPublicRecorder.stopPred from OwfCommit.Recording.HeavySources.PublicRecorder

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ) (normal : (ProtocolGrid.schedule I.wire f).normal n = true)
  (L : InstrumentReflection.Implementation C) (sign : Bool) {Ω E : Type} [Fintype Ω] [Fintype E]

private abbrev Copy (I : Index F) (f : FunctionFamily d) (n : ℕ) := Fin ((ProtocolGrid.schedule I.wire f).copies.count n)
variable (template : Copy I f n → Transcript → Message → C.Control → Plan Ω E (Bits (F.width n)) C.memory)
  (blank : Fin C.memory) (accuracy b estimates ref : ℕ) (reference : Fin ref)
  (estimate : Copy I f n → Transcript → C.Control → Instrument (Option (Fin estimates)) C.memory)
  (repair : HeavyPublicRecorder.SourceRepair I f C n normal L sign template blank accuracy b estimates)

/-- The ordinary test of the concrete public recorder represents the
ordinary test of the original sender on the same public protocol. -/
def recorder :
    OpeningRepresentation.Map
      (HeavyPublicRecorder.recorder I f C n normal L sign template blank accuracy b estimates ref reference
        estimate repair).opening
      (NativeSenderOpening.test C (PublicTheorem.protocol I.wire f) n ((ExchangeGrammar.rule I.wire f).valid n)) :=
  let J := OwfCommit.HeavyPublicRecorder.anchor I f C n normal L sign template blank accuracy
  let slots := HeavyBankSize.capacity I f n (OwfCommit.HeavyPublicRecorder.stopPred I f n accuracy + 1)
  native C (retainedLayout J slots ref) (Layout.product C.output (retainedCount J slots ref))
    (retainedBlank J slots ref reference) (PublicTheorem.protocol I.wire f) n ((ExchangeGrammar.rule I.wire f).valid n)

/-- Use an opening-interface map for the original native sender to obtain
an opening-interface map for the actual public recorder. -/
def toInterface {target : OpeningTest}
    (original : OpeningRepresentation.Map
      (NativeSenderOpening.test C (PublicTheorem.protocol I.wire f) n ((ExchangeGrammar.rule I.wire f).valid n))
      target) :
    OpeningRepresentation.Map
      (HeavyPublicRecorder.recorder I f C n normal L sign template blank accuracy b estimates ref reference
        estimate repair).opening target :=
  compose (recorder I f C n normal L sign template blank accuracy b estimates ref reference estimate repair) original

end Public

end
end OwfCommit.HeavyOpeningMap
