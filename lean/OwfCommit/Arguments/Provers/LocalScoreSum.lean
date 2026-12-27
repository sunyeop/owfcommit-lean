import OwfCommit.Arguments.Provers.LocalOpening

/-! Sum the opening scores on one original prover history. A recorded
public label is only relevant to that history and a real zero edge. -/
namespace OwfCommit.NPLocalScoreSum

open Matrix HamiltonianProtocol ResponseMeasurement EdgeDephasing
open ProverResponseLaw ProverInstruments ArgumentReduction CircuitSoundness RecordedConflict
open NPLocalOpening
open scoped Classical ComplexOrder MatrixOrder

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 1600

set_option allowUnsafeReducibility true in
attribute [local reducible] OpeningMixture.mix

open private OwfCommit.CircuitSoundness.Length.controlledTest from OwfCommit.Arguments.Soundness.CircuitSoundness
open private OwfCommit.NPResponseRegisters.chosenEdge from OwfCommit.Arguments.Provers.ResponseRegisters
open private OwfCommit.OpeningMixture.coords OwfCommit.OpeningMixture.branch
  OwfCommit.OpeningMixture.prob OwfCommit.OpeningMixture.prob_nonneg OwfCommit.OpeningMixture.prob_mass
  from OwfCommit.Opening.OpeningMixture
open private OwfCommit.NPGraphPreparation.place OwfCommit.NPGraphPreparation.branchKraus
  OwfCommit.NPGraphPreparation.branchRank OwfCommit.NPGraphPreparation.EdgeChoice
  OwfCommit.NPGraphPreparation.edgeKraus OwfCommit.NPGraphPreparation.armWeight
  OwfCommit.NPGraphPreparation.arm_nonneg OwfCommit.NPGraphPreparation.atEdge_apply
  OwfCommit.NPGraphPreparation.scaled_conjugation from OwfCommit.Arguments.Provers.GraphPreparation
open private OwfCommit.HeavyOpeningMap.inject OwfCommit.HeavyOpeningMap.right_read from OwfCommit.Recording.HeavySources.OpeningMap

local notation "push" => CHVBranchTransport.embed

private theorem score_zero {d : ℕ} (E : Operator d) (verify bit : Fin d → Bool) (measureBit : Bool) :
    armScore E verify bit measureBit 0 = 0 := by
  have zero : screened verify bit measureBit 0 = 0 := by
    ext a b : 1
    cases measureBit <;> simp [screened,selection,XorHybrid.dephase]
  rw [armScore,zero,Matrix.mul_zero]
  simp

/-- Evaluate the original verification, optional bit measurement and
continuation effect on a supplied operator in the test's register. -/
def scoreOn (T : OpeningTest) (P : BitProtocol) (n : ℕ) (measureBit : Bool) (ρ : Operator T.dim) : ℝ :=
  armScore T.effect (fun a => P.verify n (T.transcript a) (T.bit a) (T.witness a)) T.bit measureBit ρ

private theorem scoreOn_sum {ι : Type} [Fintype ι] (T : OpeningTest) (P : BitProtocol) (n : ℕ)
    (measureBit : Bool) (ρ : ι → Operator T.dim) :
    scoreOn T P n measureBit (∑ i, ρ i) = ∑ i, scoreOn T P n measureBit (ρ i) := by
  let verify := fun a => P.verify n (T.transcript a) (T.bit a) (T.witness a)
  have screen : screened verify T.bit measureBit (∑ i, ρ i) =
      ∑ i, screened verify T.bit measureBit (ρ i) := by
    ext a b : 1
    cases measureBit <;>
      simp only [screened,Bool.false_eq_true,ite_false,ite_true,selection,XorHybrid.dephase,Matrix.sum_apply]
    all_goals split_ifs <;> simp
  change (T.effect * screened verify T.bit measureBit (∑ i, ρ i)).trace.re = _
  rw [screen,Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum]
  rfl

private theorem scoreOn_scale (T : OpeningTest) (P : BitProtocol) (n : ℕ)
    (measureBit : Bool) (w : ℝ) (ρ : Operator T.dim) :
    scoreOn T P n measureBit (w • ρ) = w * scoreOn T P n measureBit ρ := by
  let verify := fun a => P.verify n (T.transcript a) (T.bit a) (T.witness a)
  have screen : screened verify T.bit measureBit (w • ρ) = w • screened verify T.bit measureBit ρ := by
    ext a b : 1
    cases measureBit <;>
      simp only [screened,Bool.false_eq_true,ite_false,ite_true,selection,XorHybrid.dephase,Matrix.smul_apply]
    all_goals split_ifs <;> simp
  change (T.effect * screened verify T.bit measureBit (w • ρ)).trace.re =
    w * (T.effect * screened verify T.bit measureBit ρ).trace.re
  rw [screen,Matrix.mul_smul,Matrix.trace_smul]
  change ((w : ℂ) * _).re = _
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

private def branchPlacement {ι : Type} [Fintype ι] (T : ι → OpeningTest) (i : ι) :
    Fin (T i).dim ↪ Fin (Fintype.card (Σ j, Fin (T j).dim)) where
  toFun a := (OwfCommit.OpeningMixture.coords T).symm ⟨i,a⟩
  inj' a b same := by simpa using (OwfCommit.OpeningMixture.coords T).symm.injective same

private theorem place_insert {ι : Type} [Fintype ι] (T : ι → OpeningTest) (i : ι) :
    OwfCommit.NPGraphPreparation.place T i = ProverResponseLaw.insert (branchPlacement T i) := by
  ext a b : 1
  let e := OwfCommit.OpeningMixture.coords T
  change (if e a = ⟨i,b⟩ then (1 : ℂ) else 0) = if a = e.symm ⟨i,b⟩ then 1 else 0
  by_cases same : e a = ⟨i,b⟩
  · rw [ite_eq_left same,ite_eq_left (e.eq_symm_apply.mpr same)]
  · rw [ite_eq_right same,ite_eq_right (fun h => same (e.eq_symm_apply.mp h))]

private theorem block_intertwines {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : ι → OpeningTest) (i : ι) :
    (blockDiagonal' fun j => (T j).effect) * OwfCommit.HeavyOpeningMap.inject (d := fun j => (T j).dim) i =
      OwfCommit.HeavyOpeningMap.inject (d := fun j => (T j).dim) i * (T i).effect := by
  ext ⟨j,x⟩ a : 1
  rw [OwfCommit.HeavyOpeningMap.right_read]
  by_cases same : j = i
  · subst j
    rw [Matrix.blockDiagonal'_apply_eq]
    simp [Matrix.mul_apply,OwfCommit.HeavyOpeningMap.inject]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ same]
    have off (y : Fin (T i).dim) :
        (OwfCommit.HeavyOpeningMap.inject (d := fun j => (T j).dim) i) ⟨j,x⟩ y = 0 := by
      simp [OwfCommit.HeavyOpeningMap.inject,show (⟨j,x⟩ : Σ j, Fin (T j).dim) ≠ ⟨i,y⟩
        from fun eq => same (congrArg Sigma.fst eq)]
    simp [Matrix.mul_apply,off]

private theorem scoreOn_place {ι : Type} [Fintype ι] [DecidableEq ι] (T : ι → OpeningTest)
    (w : ι → ℝ) (nonneg : ∀ i, 0 ≤ w i) (mass : ∑ i, w i ≤ 1)
    (P : BitProtocol) (n : ℕ) (i : ι) (measureBit : Bool) (ρ : Operator (T i).dim) :
    scoreOn (OpeningMixture.mix T w nonneg mass) P n measureBit
      (push (OwfCommit.NPGraphPreparation.place T i) ρ) = scoreOn (T i) P n measureBit ρ := by
  let S := OpeningMixture.mix T w nonneg mass
  let e := OwfCommit.OpeningMixture.coords T
  let f := branchPlacement T i
  let J := OwfCommit.HeavyOpeningMap.inject (d := fun j => (T j).dim) i
  have effect : S.effect * OwfCommit.NPGraphPreparation.place T i =
      OwfCommit.NPGraphPreparation.place T i * (T i).effect := by
    change ((blockDiagonal' fun j => (T j).effect).submatrix e e) *
      J.submatrix e (Equiv.refl _) = J.submatrix e (Equiv.refl _) * (T i).effect
    rw [Matrix.submatrix_mul_equiv,block_intertwines T i]
    calc
      _ = J.submatrix e (Equiv.refl _) * ((T i).effect).submatrix (Equiv.refl _) (Equiv.refl _) :=
        (Matrix.submatrix_mul_equiv _ _ e (Equiv.refl _) (Equiv.refl _)).symm
      _ = _ := rfl
  have coordinate (a : Fin (T i).dim) : e (f a) = ⟨i,a⟩ := e.apply_symm_apply _
  rw [place_insert] at effect ⊢
  apply armScore_push f S.effect (T i).effect effect
  · intro a
    change P.verify n ((T (e (f a)).1).transcript (e (f a)).2)
      ((T (e (f a)).1).bit (e (f a)).2) ((T (e (f a)).1).witness (e (f a)).2) = _
    rw [coordinate a]
  · intro a
    change (T (e (f a)).1).bit (e (f a)).2 = (T i).bit a
    rw [coordinate a]

variable {K : ReductionModel} {R : Relation} {U : Family R} {D : WitnessPreservingReduction K R}
  {A : U.Program} {P : BitProtocol} {n size : ℕ}

private def patternScore (p : Prepared (U.machines.Memory A n) P n) {m : ℕ} (s : Fin m)
    (pattern : Fin m → Bool) (measureBit : Bool) (ρ : Operator p.quantum.1) : ℝ :=
  if pattern s = false then
    ((edgeOrder p.graph.vertices)[s.val]?).elim 0 (fun e => recordedScore p e pattern measureBit ρ)
  else 0

/-- If the slot is real, sum precisely the patterns whose selected edge
is zero. A padded slot has no recorded contribution. -/
def recordedTotal (p : Prepared (U.machines.Memory A n) P n) {m : ℕ} (s : Fin m)
    (measureBit : Bool) (ρ : Operator p.quantum.1) : ℝ :=
  ((edgeOrder p.graph.vertices)[s.val]?).elim 0 fun e =>
    ∑ pattern ∈ (Finset.univ.filter fun pattern : Fin m → Bool => pattern s = false),
      recordedScore p e pattern measureBit ρ

private theorem pattern_sum (p : Prepared (U.machines.Memory A n) P n) {m : ℕ} (s : Fin m)
    (measureBit : Bool) (ρ : Operator p.quantum.1) :
    (∑ pattern, patternScore p s pattern measureBit ρ) = recordedTotal p s measureBit ρ := by
  cases h : (edgeOrder p.graph.vertices)[s.val]? with
  | none => simp [patternScore,recordedTotal,h]
  | some e => simp [patternScore,recordedTotal,h,Finset.sum_filter]

/-- The corresponding coherent sum only remembers earlier opening bits. -/
def coherentTotal (p : Prepared (U.machines.Memory A n) P n) {m : ℕ} (s : Fin m)
    (measureBit : Bool) (ρ : Operator p.quantum.1) : ℝ :=
  ∑ past : Fin s.val → Bool, coherentScore p s past measureBit ρ

section Global

variable (index : Fin size ≃ (before U D A P n).support) (m : ℕ)
  (capacity : NPResponseRegisters.Capacity index m) (positive : 0 < m)

local notation "L₀" => (NPResponseRegisters.length index m capacity positive)
local notation "Q₀" => (NativeResponseSectors.round index m)
local notation "S₀" => (NativeResponseSectors.sectors index m)
local notation "p[" i "]" => (index i).val
local notation "leaf[" s "]" => OwfCommit.CircuitSoundness.Length.controlledTest L₀ s
local notation "key[" k "]" => (L₀).registers.blocks.publicIndex k

set_option allowUnsafeReducibility true in
attribute [local reducible] NPResponseRegisters.length NativeResponseSectors.sectors

def recordedArm (i : Fin size) (s : Fin m) (k : Fin ((L₀).publicRecords s).size)
    (measureBit : Bool) (ρ : Operator p[i].quantum.1) : ℝ :=
  let T := leaf[s] k
  armScore T.effect (fun a => P.verify n (T.transcript a) (T.bit a) (T.witness a)) T.bit
    measureBit (push (NPGraphPreparation.recordedKraus L₀ s k *
      NPResponsePreparation.fullColumns S₀ i) ρ)

private theorem recordedArm_terms (i : Fin size) (s : Fin m) (k : Fin ((L₀).publicRecords s).size)
    (measureBit : Bool) (ρ : Operator p[i].quantum.1) :
    recordedArm index m capacity positive i s k measureBit ρ =
      if (key[k]).1 = i then patternScore p[i] s (key[k]).2 measureBit ρ else 0 := by
  by_cases same : (key[k]).1 = i
  · rw [ite_eq_left same]
    let pattern := (key[k]).2
    have pair : key[k] = (i,pattern) := Prod.ext same rfl
    have inactive (h : OwfCommit.NPResponseRegisters.chosenEdge index m s (key[k]) = none) :
        recordedArm index m capacity positive i s k measureBit ρ = 0 := by
      have kz := recordedKraus_inactive index m capacity positive s k h
      simp only [recordedArm,kz,Matrix.zero_mul,CHVBranchTransport.embed,score_zero]
    cases bit : pattern s with
    | true =>
      have kz : OwfCommit.NPResponseRegisters.chosenEdge index m s (key[k]) = none := by
        rw [pair]
        simp [OwfCommit.NPResponseRegisters.chosenEdge,bit]
      simpa only [patternScore,show (key[k]).2 = pattern from rfl,bit,Bool.true_eq_false,ite_false]
        using inactive kz
    | false =>
      cases hit : (edgeOrder p[i].graph.vertices)[s.val]? with
      | none =>
        have kz : OwfCommit.NPResponseRegisters.chosenEdge index m s (key[k]) = none := by
          rw [pair]
          simp [OwfCommit.NPResponseRegisters.chosenEdge,bit,hit]
        simpa only [patternScore,show (key[k]).2 = pattern from rfl,bit,ite_true,hit,Option.elim_none]
          using inactive kz
      | some e =>
        simpa only [recordedArm,patternScore,show (key[k]).2 = pattern from rfl,bit,ite_true,hit,Option.elim_some]
          using recordedScore_eq index m capacity positive i s k pattern pair e hit bit measureBit ρ
  · rw [ite_eq_right same]
    have kz := recordedKraus_foreign index m capacity positive i s k same
    simp only [recordedArm,kz,CHVBranchTransport.embed,Matrix.zero_mul,score_zero]

/-- The graph test's whole recorded-arm score for one history. Its
right-hand side has no sum over prepared histories or public-record keys. -/
theorem recorded_sum (i : Fin size) (s : Fin m) (measureBit : Bool) (ρ : Operator p[i].quantum.1) :
    (∑ k : Fin ((L₀).publicRecords s).size, recordedArm index m capacity positive i s k measureBit ρ) =
      recordedTotal p[i] s measureBit ρ := by
  let value (k : (L₀).registers.blocks.PublicKey) :=
    if k.1 = i then patternScore p[i] s k.2 measureBit ρ else 0
  have terms (k : Fin ((L₀).publicRecords s).size) :
      recordedArm index m capacity positive i s k measureBit ρ = value (key[k]) :=
    recordedArm_terms index m capacity positive i s k measureBit ρ
  have reindexed : (∑ k : Fin ((L₀).publicRecords s).size, value (key[k])) = ∑ k, value k :=
    (L₀).registers.blocks.publicIndex.sum_comp value
  refine (Finset.sum_congr rfl fun k _ => terms k).trans (reindexed.trans ?_)
  change (∑ k : Fin size × (Fin m → Bool), value k) = _
  rw [Fintype.sum_prod_type,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simpa only [value,ite_true] using pattern_sum p[i] s measureBit ρ
  · intro j _ different
    simp [value,different]

def coherentArm (i : Fin size) (s : Fin m) (past : Fin s.val → Bool)
    (measureBit : Bool) (ρ : Operator p[i].quantum.1) : ℝ :=
  let T := (Q₀).accepted.coherent s
  armScore T.effect (fun a => P.verify n (T.transcript a) (T.bit a) (T.witness a)) T.bit
    measureBit (push (NPGraphPreparation.coherentKraus Q₀ s past *
      NPResponsePreparation.fullColumns S₀ i) ρ)

theorem coherent_sum (i : Fin size) (s : Fin m) (measureBit : Bool) (ρ : Operator p[i].quantum.1) :
    (∑ past : Fin s.val → Bool, coherentArm index m i s past measureBit ρ) =
      coherentTotal p[i] s measureBit ρ := by
  apply Finset.sum_congr rfl
  intro past _
  exact coherentScore_eq index m i s past measureBit ρ

/-- Score the original quarter-weight coherent arm and three-quarter-weight
recorded arm using only the fixed history's own operations. -/
theorem arm_sums (i : Fin size) (s : Fin m) (measureBit : Bool) (ρ : Operator p[i].quantum.1) :
    (1/4 : ℝ) * (∑ past : Fin s.val → Bool, coherentArm index m i s past measureBit ρ) +
      (3/4 : ℝ) * (∑ k : Fin ((L₀).publicRecords s).size, recordedArm index m capacity positive i s k measureBit ρ) =
        (1/4 : ℝ) * coherentTotal p[i] s measureBit ρ + (3/4 : ℝ) * recordedTotal p[i] s measureBit ρ := by
  rw [coherent_sum,recorded_sum]

local notation "arms" => OwfCommit.OpeningMixture.branch (Q₀).accepted.coherent (L₀).recordedTest
local notation "output[" i "]" => NPResponsePreparation.fullColumns S₀ i

private theorem score_edgeKraus (s : Fin m) (b : Bool)
    (k : Fin (OwfCommit.NPGraphPreparation.branchRank L₀ (b,s))) (measureBit : Bool)
    (W : Operator (L₀).dim) :
    scoreOn (L₀).test P n measureBit (push (OwfCommit.NPGraphPreparation.edgeKraus L₀ s ⟨b,k⟩) W) =
      OwfCommit.NPGraphPreparation.armWeight b *
        scoreOn (arms (b,s)) P n measureBit
          (push (OwfCommit.NPGraphPreparation.branchKraus L₀ (b,s) k) W) := by
  let B := OwfCommit.NPGraphPreparation.branchKraus L₀ (b,s) k
  let J := OwfCommit.NPGraphPreparation.place arms (b,s)
  let w := OwfCommit.NPGraphPreparation.armWeight b
  have weighted : push (OwfCommit.NPGraphPreparation.edgeKraus L₀ s ⟨b,k⟩) W = w • push (J * B) W := by
    change (Real.sqrt w • (J * B)) * W * (Real.sqrt w • (J * B))ᴴ = _
    rw [OwfCommit.NPGraphPreparation.scaled_conjugation,← pow_two,
      Real.sq_sqrt (OwfCommit.NPGraphPreparation.arm_nonneg b)]
    rfl
  rw [weighted,scoreOn_scale,← CHVBranchTransport.embed_embed J B W]
  exact congrArg (w * ·) (scoreOn_place arms OwfCommit.OpeningMixture.prob
    OwfCommit.OpeningMixture.prob_nonneg (OwfCommit.OpeningMixture.prob_mass positive)
    P n (b,s) measureBit (push B W))

private theorem coherent_reindex (i : Fin size) (s : Fin m) (measureBit : Bool) (ρ : Operator p[i].quantum.1) :
    (∑ k : Fin (OwfCommit.NPGraphPreparation.branchRank L₀ (false,s)), scoreOn (arms (false,s)) P n measureBit
      (push (OwfCommit.NPGraphPreparation.branchKraus L₀ (false,s) k) (push (output[i]) ρ))) =
        ∑ past : Fin s.val → Bool, coherentArm index m i s past measureBit ρ := by
  let equiv := (Fintype.equivFin (Fin s.val → Bool)).symm
  have each (k : Fin (OwfCommit.NPGraphPreparation.branchRank L₀ (false,s))) :
      scoreOn (arms (false,s)) P n measureBit
        (push (OwfCommit.NPGraphPreparation.branchKraus L₀ (false,s) k) (push (output[i]) ρ)) =
      coherentArm index m i s (equiv k) measureBit ρ := by
    change scoreOn ((Q₀).accepted.coherent s) P n measureBit
      (push (NPGraphPreparation.coherentKraus Q₀ s (equiv k)) (push (output[i]) ρ)) = _
    rw [CHVBranchTransport.embed_embed]
    rfl
  exact (Finset.sum_congr rfl fun k _ => each k).trans
    (equiv.sum_comp (fun past => coherentArm index m i s past measureBit ρ))

private theorem recorded_reindex (i : Fin size) (s : Fin m) (measureBit : Bool) (ρ : Operator p[i].quantum.1) :
    (∑ k : Fin (OwfCommit.NPGraphPreparation.branchRank L₀ (true,s)), scoreOn (arms (true,s)) P n measureBit
      (push (OwfCommit.NPGraphPreparation.branchKraus L₀ (true,s) k) (push (output[i]) ρ))) =
        ∑ k : Fin ((L₀).publicRecords s).size, recordedArm index m capacity positive i s k measureBit ρ := by
  apply Finset.sum_congr rfl
  intro k _
  let J := OwfCommit.NPGraphPreparation.place (leaf[s]) k
  let B := NPGraphPreparation.recordedKraus L₀ s k
  change scoreOn ((L₀).recordedTest s) P n measureBit (push (J * B) (push (output[i]) ρ)) = _
  rw [← CHVBranchTransport.embed_embed J B, CHVBranchTransport.embed_embed B]
  exact scoreOn_place (leaf[s]) ((L₀).publicWeight s)
    (fun k => (L₀).publicWeight_eq s k ▸ ((L₀).publicRecords s).weight_nonneg k)
    (by simpa only [(L₀).publicWeight_eq] using ((L₀).publicRecords s).weight_mass)
    P n k measureBit (push (B * output[i]) ρ)

/-- The original selected-edge preparation, verification and continuation
have the sum of the two history-local scores. This works on arbitrary
input operators and for either opening-bit measurement choice. -/
theorem atEdge_score (i : Fin size) (s : Fin m) (measureBit : Bool) (ρ : Operator p[i].quantum.1) :
    scoreOn (L₀).test P n measureBit
      ((NPResponsePreparation.localPreparation (NPGraphPreparation.atEdge L₀ s) S₀ i).apply ρ) =
        (1/4 : ℝ) * coherentTotal p[i] s measureBit ρ + (3/4 : ℝ) * recordedTotal p[i] s measureBit ρ := by
  rw [NPResponsePreparation.localPreparation,NPResponsePreparation.afterIsometry_apply,
    OwfCommit.NPGraphPreparation.atEdge_apply]
  change scoreOn (L₀).test P n measureBit
    (∑ c : OwfCommit.NPGraphPreparation.EdgeChoice L₀ s,
      push (OwfCommit.NPGraphPreparation.edgeKraus L₀ s c) (push (output[i]) ρ)) = _
  rw [Fintype.sum_sigma]
  let W := push (output[i]) ρ
  let total (b : Bool) :=
    ∑ k : Fin (OwfCommit.NPGraphPreparation.branchRank L₀ (b,s)),
      push (OwfCommit.NPGraphPreparation.edgeKraus L₀ s ⟨b,k⟩) W
  change scoreOn (L₀).test P n measureBit (∑ b, total b) = _
  refine (scoreOn_sum _ _ _ _ total).trans ?_
  rw [Fintype.sum_bool]
  have perArm (b : Bool) :
      scoreOn (L₀).test P n measureBit (total b) = OwfCommit.NPGraphPreparation.armWeight b *
        ∑ k : Fin (OwfCommit.NPGraphPreparation.branchRank L₀ (b,s)),
          scoreOn (arms (b,s)) P n measureBit (push (OwfCommit.NPGraphPreparation.branchKraus L₀ (b,s) k) W) := by
    unfold total
    refine (scoreOn_sum _ _ _ _ _).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => score_edgeKraus index m capacity positive s b k measureBit W
  rw [perArm false,perArm true]
  have hfalse := coherent_reindex index m capacity positive i s measureBit ρ
  have htrue := recorded_reindex index m capacity positive i s measureBit ρ
  rw [add_comm]
  exact (congrArg₂ (fun a b : ℝ => (1/4 : ℝ)*a + (3/4 : ℝ)*b) hfalse htrue).trans
    (arm_sums index m capacity positive i s measureBit ρ)

end Global
end
end OwfCommit.NPLocalScoreSum
