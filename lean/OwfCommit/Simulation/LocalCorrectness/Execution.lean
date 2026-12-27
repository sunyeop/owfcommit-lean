import OwfCommit.Simulation.LocalCorrectness.Rows
import OwfCommit.Arguments.Graph.ProverResponseLaw
import OwfCommit.Simulation.SimulatorCost

/-! Compose a physical word from local prefix checks. Children all execute
the same remaining word, on their respective saved basis sectors. This
models coherent control, including early termination and zero-width calls. -/
namespace OwfCommit.LocalSimulation
open ClassicalInteraction Matrix RewindCircuit SimulatorCost
open AdaptivePath MatchedKrausError
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {d e w : ℕ} {Ω : Type} {G : GateSet}

/-- A step is checked only at the current live basis sector. The continuation
for a particular fine outcome starts in that outcome's actual basis sector.
At a leaf the remaining gates must place the output at its final address. -/
def Executes : (T : Tree Ω d) → List (Step G e) → Rect d e → (T.Path → Rect d e) → Prop
  | .leaf _, word, start, finish => run word * start = finish ()
  | @Tree.step _ _ m K next, word, start, finish =>
    ∃ (head tail : List (Step G e)) (sector : Fin m → Fin d ↪ Fin e),
      word = head ++ tail ∧
      run head * start = ∑ i, ProverResponseLaw.insert (sector i) * K i ∧
      ∀ i, Executes (next i) tail (ProverResponseLaw.insert (sector i)) (fun p => finish ⟨i,p⟩)

theorem executes_paths (T : Tree Ω d) (word : List (Step G e))
    (start : Rect d e) (finish : T.Path → Rect d e) (ran : Executes T word start finish) :
    run word * start = ∑ p : T.Path, finish p * T.product p := by
  induction T generalizing word start with
  | leaf o =>
    change run word * start = ∑ p : Unit, finish p * (1 : Operator d)
    rw [Fintype.sum_unique,Matrix.mul_one]
    exact ran
  | @step m K next ih =>
    obtain ⟨head,tail,sector,rfl,stepOK,rest⟩ := ran
    change _ = ∑ p : (i : Fin m) × (next i).Path, finish p * _
    rw [run_append,Matrix.mul_assoc,stepOK,Matrix.mul_sum,Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Matrix.mul_assoc,ih i tail _ _ (rest i),Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    rw [Matrix.mul_assoc]
    rfl

/-- Include a private register at one fixed environment label. -/
def outputSector (E : Rect (d*w) e) (i : Fin w) : Rect d e :=
  fun a j => E a (finProdFinEquiv (j,i))

theorem matrix_by_slots (E : Rect (d*w) e) (L : Fin w → Operator d) :
    E * columns L = ∑ i, outputSector E i * L i := by
  ext a b : 1
  rw [Matrix.mul_apply,← (finProdFinEquiv : Fin d × Fin w ≃ _).sum_comp,
    Fintype.sum_prod_type_right,Matrix.sum_apply]
  simp [outputSector,columns,Matrix.mul_apply]

theorem executes_columns (T : Tree Ω d) (word : List (Step G e)) (start : Rect d e)
    (E : Rect (d*w) e) (addr : T.Path ↪ Fin w)
    (ran : Executes T word start (fun p => outputSector E (addr p))) :
    run word * start = E * columns (Tree.padded addr T.product) := by
  rw [executes_paths _ _ _ _ ran,matrix_by_slots]
  apply Finset.sum_of_injOn addr addr.injective.injOn
  · intro _ _
    exact Finset.mem_univ _
  · intro i _ missing
    have outside : ¬∃ p, addr p = i := by
      rintro ⟨p,rfl⟩
      exact missing ⟨p,Finset.mem_univ _,rfl⟩
    simp [Tree.padded,outside]
  · intro p _
    rw [Tree.padded_at]

end
end OwfCommit.LocalSimulation
