import OwfCommit.Strings.Arm

/-! The continuation of one string sender is evaluated on its actual retained
state. Grouping the accepted amplitudes by the marker discards exactly the
coherence between different preceding bit strings. -/

namespace OwfCommit.StringCommitment

open Matrix ProverInstruments
open SimulatorCost (run)
open ProverResponseLaw (insert)
open CHVBranchTransport (embed embed_embed)
open EdgeDephasing (selection selectionProjector selection_eq_conjugation)
open TerminalCircuitArm (Coord branch marked_score)
open TerminalCircuitView (View)
open NPLocalOpening (armScore screened openingTest_score)
open scoped Classical ComplexOrder
noncomputable section

set_option backward.isDefEq.respectTransparency false

open private OwfCommit.ResponseMeasurement.proj_pos
  OwfCommit.ResponseMeasurement.proj_complement from OwfCommit.Quantum.ResponseMeasurement

private theorem gram {G d} (U : List (SimulatorCost.Step G d)) :
    (run U)ᴴ * run U = 1 :=
  Unitary.coe_star_mul_self
    (⟨run U, Matrix.mem_unitaryGroup_iff.mpr (SimulatorCost.run_unitary U)⟩ :
      unitaryGroup (Fin d) ℂ)

variable {m : ℕ → ℕ} (P : BitProtocol) (A : Sender m) (n : ℕ) (x : Row)
    (ρ : State (2^A.width n))

/-- One joint test for every message bit. The rotation and acceptance
predicate defining the effect are independent of the number of positions. -/
def test : StringOpening.Test (m n) where
  dim := 2^A.width n
  transcript i _ := slot P n i.val x.1
  bit i a := (outputs A n x a i).1
  witness i a := (outputs A n x a i).2
  state := embed (run (A.prepare n x.1 x.2)) ρ.density
  effect := (run (A.read n x.1 x.2))ᴴ * selectionProjector (A.accept n x.1 x.2) *
    run (A.read n x.1 x.2)
  state_pos := ρ.positive.mul_mul_conjTranspose_same _
  trace_le_one := by
    rw [embed, Matrix.trace_mul_cycle, gram, Matrix.one_mul, ρ.normalized]
    simp
  effect_pos := (OwfCommit.ResponseMeasurement.proj_pos _).conjTranspose_mul_mul_same _
  effect_le_one := by
    have h := (OwfCommit.ResponseMeasurement.proj_complement (A.accept n x.1 x.2)).conjTranspose_mul_mul_same
      (run (A.read n x.1 x.2))
    simpa only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,gram] using h
  classical_state _ _ _ ne := (ne rfl).elim
  classical_effect _ _ _ ne := (ne rfl).elim

private theorem sum_score {d : ℕ} {ι : Type} [Fintype ι] (V : View d)
    (t : Transcript) (b : Bool) (σ : ι → Operator d) :
    V.score P n t b (∑ i, σ i) = ∑ i, V.score P n t b (σ i) := by
  let Q := V.probe P n t
  have screen : screened Q.valid Q.bit b (∑ i, σ i) =
      ∑ i, screened Q.valid Q.bit b (σ i) := by
    ext a c : 1
    cases b <;>
      simp only [screened,Bool.false_eq_true,ite_false,ite_true,selection,XorHybrid.dephase,Matrix.sum_apply]
    all_goals split_ifs <;> simp
  change (Q.effect * screened Q.valid Q.bit b (∑ i, σ i)).trace.re = _
  rw [screen,Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum]
  rfl

private theorem sum_marker {d k : ℕ} (ok : Fin d → Bool) (tag : Fin d → Bits k)
    (σ : Operator d) (a c : Fin d) :
    (∑ y : Bits k, selection (fun z => ok z && decide (tag z = y)) σ) a c =
      if tag a = tag c then selection ok σ a c else 0 := by
  rw [Matrix.sum_apply,Finset.sum_eq_single_of_mem (tag a) (Finset.mem_univ _)]
  · by_cases h : tag a = tag c <;> simp [selection,h,eq_comm (a := tag c) (b := tag a)]
  · intro y _ hy
    simp [selection,Ne.symm hy]

private theorem branch_state (i : Fin (m n)) :
    (∑ y : Bits i.val, embed (branch (r := 0) (Function.Embedding.refl _)
      (A.prepare n x.1 x.2) (valid P A n x) (earlier A n x i) [] y) ρ.density) =
      ((test P A n x ρ).data P n (m n)).hybridState i.val := by
  have ident : ProverResponseLaw.insert (Function.Embedding.refl (Coord (A.width n))) = 1 := by
    ext a c : 1
    simp [ProverResponseLaw.insert,Matrix.one_apply]
  have project (f : Coord (A.width n) → Bool) :
      embed (selectionProjector f * run (A.prepare n x.1 x.2)) ρ.density =
        selection f (test P A n x ρ).state := by
    rw [← embed_embed,selection_eq_conjugation]
    rfl
  simp only [branch,run,TerminalCircuitArm.empty,ident,Matrix.one_mul,Matrix.mul_one,project]
  ext a c : 1
  have agree : earlier A n x i a = earlier A n x i c ↔
      (test P A n x ρ).Agrees i.val a c :=
    ⟨fun h j hj => congrFun h ⟨j.val,hj⟩,
      fun h => funext fun j => h ⟨j.val,j.isLt.trans i.isLt⟩ j.isLt⟩
  rw [sum_marker,(test P A n x ρ).prefix_entry P n (le_refl (m n)),if_congr agree rfl rfl]
  rfl

/-- Each physical arm agrees with the corresponding one-bit opening test,
including its unnormalized probability of joint acceptance. -/
theorem arm_score (i : Fin (m n)) (b : Bool) :
    (arm P A n x i).score P n (slot P n i.val x.1) b ρ.density =
      OpeningMixture.score ((test P A n x ρ).selected P n (le_refl (m n)) i) P n b := by
  rw [arm,marked_score]
  simp only [Finset.filter_true_of_mem (fun _ _ => trivial)]
  rw [← sum_score,branch_state,← openingTest_score]
  obtain ⟨ht,hb,hw,hs,he⟩ := (test P A n x ρ).real_position P n (le_refl (m n)) i
  have cast : Fin.castLE (le_refl (m n)) i = i := rfl
  rw [cast] at ht hb hw hs he
  rw [ht,hb,hw,hs,he]
  rfl

/-- Summing the signed differences of the physical arms gives the change
caused by measuring the entire verified message. -/
theorem arm_sum :
    (∑ i : Fin (m n), ((arm P A n x i).score P n (slot P n i.val x.1) false ρ.density -
      (arm P A n x i).score P n (slot P n i.val x.1) true ρ.density)) =
      (test P A n x ρ).signedGap P n := by
  rw [← (test P A n x ρ).sum_selected P n (le_refl (m n))]
  apply Finset.sum_congr rfl
  intro i _
  rw [arm_score,arm_score]
  rfl

end
end OwfCommit.StringCommitment
