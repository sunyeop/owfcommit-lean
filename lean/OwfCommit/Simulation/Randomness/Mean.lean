import OwfCommit.Simulation.Randomness.Trial

/-! Uniform averages with values in a real module, including joint operators.
Two involutions account for exposing a fresh coordinate and for partitioning
independent tapes into disclosed and undisclosed coordinates. -/
namespace OwfCommit.SimulatorCoinsMean

open ClassicalInteraction AdaptivePath AdaptiveVerifierTree AdaptiveFairDraw
open scoped BigOperators Classical ENNReal
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {X Y M : Type} [Fintype X] [Fintype Y] [AddCommMonoid M] [Module ℝ M]

def avg (f : X → M) : M := (Fintype.card X : ℝ)⁻¹ • ∑ x, f x

theorem avg_congr {f g : X → M} (same : ∀ x, f x = g x) : avg f = avg g :=
  congrArg avg (funext same)

theorem avg_const [Nonempty X] (v : M) : avg (fun _ : X => v) = v := by
  rw [avg,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul,inv_mul_cancel₀,one_smul]
  exact_mod_cast Fintype.card_ne_zero

theorem avg_sum (f : Y → X → M) :
    (∑ y, avg (f y)) = avg (fun x => ∑ y, f y x) := by
  simp only [avg,← Finset.smul_sum]
  rw [Finset.sum_comm]

theorem avg_equiv (e : X ≃ Y) (f : Y → M) : avg (fun x => f (e x)) = avg f := by
  rw [avg,avg,Fintype.card_congr e,e.sum_comp]

theorem avg_prod (f : X × Y → M) :
    avg f = avg (fun x => avg (fun y => f (x,y))) := by
  simp only [avg,Fintype.card_prod,Nat.cast_mul,mul_inv,Fintype.sum_prod_type,
    ← Finset.smul_sum,smul_smul]

theorem avg_uniform [Nonempty X] (f : X → M) :
    (∑ x, (PMF.uniformOfFintype X x).toReal • f x) = avg f := by
  simp only [avg,PMF.uniformOfFintype_apply,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    ← Finset.smul_sum]

theorem avg_map [Nonempty X] (g : X → Y) (f : Y → M) :
    (∑ y, ((PMF.uniformOfFintype X).map g y).toReal • f y) = avg (fun x => f (g x)) := by
  let μ := PMF.uniformOfFintype X
  have mass (y : Y) : ((μ.map g) y).toReal = ∑ x, if y = g x then (μ x).toReal else 0 := by
    rw [PMF.map_apply,tsum_fintype,ENNReal.toReal_sum (fun x _ => by
      split <;> simp [μ.apply_ne_top])]
    apply Finset.sum_congr rfl
    intro x _
    split <;> simp
  change (∑ y, ((μ.map g) y).toReal • f y) = _
  simp only [mass,Finset.sum_smul,ite_smul,zero_smul]
  rw [Finset.sum_comm,← avg_uniform]
  simp [μ]

theorem avg_bind {Ω : Type} {d r : ℕ} [Nonempty X] {T : Tree X d}
    (draw : Follows T (PMF.uniformOfFintype X))
    (next : X → Tree Ω d) (z : Ω) (ρ : JointOperator d r) :
    (T.bind next).apply z ρ = avg (fun x => (next x).apply z ρ) := by
  rw [Tree.bind_apply,← avg_uniform]
  apply Finset.sum_congr rfl
  intro x _
  rw [draw x ρ,tree_smul]

variable [DecidableEq X] [Nonempty Y]

/-- A uniformly drawn coordinate can be replaced by an independent uniform
symbol. The discarded symbol moves to the otherwise unused register. -/
theorem avg_update (i : X) (f : (X → Y) → M) :
    avg (fun y => avg (fun t : X → Y => f (Function.update t i y))) = avg f := by
  let swap (p : Y × (X → Y)) := (p.2 i, Function.update p.2 i p.1)
  have twice : Function.Involutive swap := by
    rintro ⟨y,t⟩
    simp [swap]
  have reindex := avg_equiv (twice.toPerm swap) (fun p => f p.2)
  rw [avg_prod,avg_prod (fun p : Y × (X → Y) => f p.2)] at reindex
  exact reindex.trans (avg_const (X := Y) (avg f))

/-- Pick coordinates in the set from the first vector and all other
coordinates from the second vector. -/
def stitch (C : Finset X) (t s : X → Y) (i : X) : Y := if i ∈ C then t i else s i

theorem avg_stitch (C : Finset X) (f : (X → Y) → M) :
    avg (fun t : X → Y => avg (fun s : X → Y => f (stitch C t s))) = avg f := by
  let swap (p : (X → Y) × (X → Y)) := (stitch C p.1 p.2,stitch C p.2 p.1)
  have twice : Function.Involutive swap := by
    rintro ⟨t,s⟩
    apply Prod.ext <;> funext i <;> by_cases mem : i ∈ C <;> simp [swap,stitch,mem]
  have reindex := avg_equiv (twice.toPerm swap) (fun p => f p.1)
  rw [avg_prod,avg_prod (fun p : (X → Y) × (X → Y) => f p.1)] at reindex
  simp only [avg_const] at reindex
  exact reindex

end
end OwfCommit.SimulatorCoinsMean
