import OwfCommit.Extraction.SenderMemory.Script
import OwfCommit.Extraction.SenderMemory.Mark
import OwfCommit.Extraction.SenderMemory.Reflect
import OwfCommit.Extraction.SenderMemory.Effects

/-! Pullback rules for the clean sign, a one-bit selector, and the
terminal computational-basis observation. -/
namespace OwfCommit.SenderMemoryDetect
open FiniteGateSet SimulatorCost Matrix
open SenderMemoryScript (Row first copy Static)
open SenderMemorySign (Uniform law)
open SenderMemoryMark (probe measure measured tag labels)
open SenderMemoryCast (asWord asWord_raw asWord_blank)
open SenderMemoryReflect (diag)
open MeasuredProgramPlan (eval)
open MeasuredProgramLocal (action block)
open SenderMemoryEffects (obs)
open VerifierInputWalk (Steps)
open PhaseProbeLoad (blank)
open RowSynthesisMoments (phase)
open EdgeDephasing (selectionProjector)
open StackProgramCode StackProgramUnary WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

set_option allowUnsafeReducibility true in
attribute [local reducible] SenderMemoryMark.measure SenderMemoryCast.asWord
  ArgumentImplementationBlock.word SenderMemoryScript.copy ArgumentImplementationCode.Block.word

variable {p t k : ℕ}

def sector (f : Fin (2^p) → Bool) (b : Bool) := selectionProjector (fun i => f i == b)

def Marks (W : Row p) (f : Fin (2^p) → Bool) : Prop :=
  ∀ k, W.env ≤ k → ∀ E : Bool → Operator (2^p),
    eval (action k W first) 1 [] E = ∑ b : Bool, (sector f b)ᴴ * E b * sector f b

def Signs (W : Row p) (f : Fin (2^p) → Bool) : Prop :=
  ∀ k, W.env ≤ k → ∀ E : Operator (2^p),
    eval (action k W (fun _ => ())) 1 [] (fun _ => E) = (diag f)ᴴ * E * diag f

variable (f : Fin (2^p) → Bool)

theorem marks (g : Steps (p+1+t)) (ok : law g (probe (f ∘ basis p))) :
    Marks (measure g) f := by
  intro k size E
  have same (b : Bool) : block (measure g) (tag t b) = sector f b := by
    ext i j : 1
    obtain ⟨y,rfl⟩ := (basis _).surjective i
    obtain ⟨x,rfl⟩ := (basis _).surjective j
    rw [measured g ok,sector,selectionProjector,diagonal_apply]
    have e (c : Bool) : tag t b = tag t c ↔ b = c := (labels t).injective.eq_iff
    by_cases h : y = x
    · subst y
      rw [ite_eq_left rfl]
      simp only [e,Function.comp_apply,beq_iff_eq,true_and]
      exact if_congr eq_comm rfl rfl
    · simp [h,(basis _).injective.eq_iff]
  have off (a : Bits (1+t)) (outside : a ∉ Set.range (labels t)) : block (measure g) a = 0 := by
    ext i j : 1
    obtain ⟨y,rfl⟩ := (basis _).surjective i
    obtain ⟨x,rfl⟩ := (basis _).surjective j
    rw [measured g ok,Matrix.zero_apply,ite_eq_right]
    exact fun h => outside ⟨_,h.2.symm⟩
  rw [MeasuredProgramLocal.apply _ _ _ size,← Finset.sum_subset
      (Finset.subset_univ (Finset.univ.map (labels t))),Finset.sum_map]
  · apply Finset.sum_congr rfl
    intro b _
    have out : first (tag t b) = b := by
      unfold first RoundSchedulePlan.pad
      rw [dite_eq_left (by simp)]
      exact Fin.append_left (fun _ : Fin 1 => b) (fun _ : Fin t => false) 0
    change (block (measure g) (tag t b))ᴴ * E (first (tag t b)) * block (measure g) (tag t b) = _
    rw [same,out]
  · intro i _ h
    rw [off i (fun ⟨b,e⟩ => h (Finset.mem_map.mpr ⟨b,Finset.mem_univ _,e⟩)),Matrix.mul_zero]

abbrev signWord (g : Steps (p+t)) := asWord p t rfl g

theorem signs (g : Steps (p+t)) (ok : law g (f ∘ basis p)) :
    Signs (signWord g) f := by
  intro k size E
  let z := fun _ : Fin t => false
  have value (x y : Bits p) (a : Bits t) :
      block (signWord g) a (basis _ y) (basis _ x) =
        if y = x ∧ a = z then (phase (f (basis _ x)) : ℂ) else 0 := by
    refine (SenderMemoryCast.read rfl g x y a (blank x t) (Fin.append y a)
      (by simp [blank,List.ofFn_fin_append,List.ofFn_const]) (List.ofFn_fin_append ..)).trans ?_
    rw [ok x _]
    simp only [(basis _).injective.eq_iff]
    apply if_congr _ rfl rfl
    constructor
    · intro eq
      exact ⟨funext fun i => by simpa [blank] using congrFun eq (Fin.castAdd t i),
        funext fun i => by simpa [blank,z] using congrFun eq (Fin.natAdd p i)⟩
    · rintro ⟨rfl,rfl⟩
      rfl
  rw [MeasuredProgramLocal.apply _ _ _ size,Finset.sum_eq_single_of_mem z (Finset.mem_univ _)]
  · have eq : block (signWord g) z = diag f := by
      ext i j : 1
      obtain ⟨y,rfl⟩ := (basis _).surjective i
      obtain ⟨x,rfl⟩ := (basis _).surjective j
      by_cases h : y = x <;>
        simp [SenderMemoryReflect.diag,value,(basis p).injective.eq_iff,h]
    rw [eq]
  · intro a _ ne
    have eq : block (signWord g) a = 0 := by
      ext i j : 1
      obtain ⟨y,rfl⟩ := (basis _).surjective i
      obtain ⟨x,rfl⟩ := (basis _).surjective j
      simp [value,ne]
    rw [eq,Matrix.mul_zero]

theorem copied {α : Type} (post : Bits p → α) (test : α → Bool) (size : p ≤ k) :
    eval (action k (copy p) post) 1 [] (obs test) =
      selectionProjector (test ∘ post ∘ (basis p).symm) := by
  have val (i a b : Fin (2^p)) :
      block (copy p) ((basis p).symm i) a b =
        if a = i then (if i = b then 1 else 0) else 0 := by
    unfold block
    rw [Equiv.apply_symm_apply]
    refine (ArgumentImplementationOutput.slice ([] : Steps p) i a b).trans ?_
    rw [SimulatorCost.run,Matrix.one_apply]
  rw [MeasuredProgramLocal.apply _ _ _ size,← Equiv.sum_comp (basis p).symm]
  ext i j : 1
  rw [Matrix.sum_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · unfold obs
    by_cases h : test (post ((basis p).symm i)) = true
    · rw [ite_eq_left h,Matrix.mul_one,Matrix.mul_apply]
      simp [Matrix.conjTranspose_apply,val,selectionProjector,diagonal_apply,h]
    · rw [ite_eq_right h,Matrix.mul_zero,Matrix.zero_mul]
      simp [selectionProjector,diagonal_apply,h]
  · intro l _ h
    unfold obs
    split
    · rw [Matrix.mul_one,Matrix.mul_apply]
      simp [Matrix.conjTranspose_apply,val,h]
    · rw [Matrix.mul_zero,Matrix.zero_mul,Matrix.zero_apply]

section Construct

variable {X : Type} {r P : X → ℕ} {u : X → Word}
    (input : Fits r u) (R : Computes r u (digits r)) (width : Computes r u (digits P))
    (F : ∀ x, Fin (2^(P x)) → Bool) (H : Uniform r u (fun x => F x ∘ basis (P x)))

include input R width H in
theorem detector :
    ∃ W : ∀ x, Row (P x), Static r u W ∧ ∀ x, Marks (W x) (F x) := by
  obtain ⟨T,g,N,C,h⟩ := SenderMemorySign.compile input R (plus input width (number input 1))
    (fun x => probe (F x ∘ basis (P x))) (SenderMemoryMark.uniform (sign := fun x => F x ∘ basis (P x)) H)
  exact ⟨fun x => measure (g x),⟨fun _ => asWord_blank _ _,
    plus input (number input 1) N,SenderMemoryMark.command g input width C⟩,fun x => marks _ _ (h x)⟩

include input R width H in
theorem processor :
    ∃ W : ∀ x, Row (P x), Static r u W ∧ ∀ x, Signs (W x) (F x) := by
  obtain ⟨T,g,N,C,h⟩ := SenderMemorySign.compile input R width (fun x => F x ∘ basis (P x)) H
  refine ⟨fun x => signWord (g x),⟨fun _ => asWord_blank _ _,N,?_⟩,fun x => signs _ _ (h x)⟩
  exact C.output fun x => congrArg (WordAlgorithmSequence.serial GateStream.encodeStep)
    (asWord_raw (p := P x) (e := T x) rfl (g x)).symm

end Construct
end
end OwfCommit.SenderMemoryDetect
