import OwfCommit.Simulation.Coherent.Place

/-! Transfer initialized columns to an arbitrary set of disjoint contiguous wire segments. -/
namespace OwfCommit.CoherentSimulationScatter

open ClassicalInteraction Matrix SimulatorCost FiniteGateSet
open VerifierInputWalk (Steps)
open StackProgramCode (Word)
open CircuitWiring (rename)
open ProverResponseLaw (insert)
open scoped Classical
open CoherentSimulationPlace (Map Sync)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 190000
set_option backward.isDefEq.respectTransparency false

variable {m n : ℕ} {f : Map} {w : f.width = m} {h : f.span ≤ n}

def fill (e : Fin m ↪ Fin n) (base : Bits n) (x : Bits m) (j : Fin n) : Bool :=
  if hj : j ∈ Set.range e then x hj.choose else base j

theorem inside (e : Fin m ↪ Fin n) (base : Bits n) (x : Bits m) :
    fill e base x ∘ e = x := by
  funext i
  have hit : e i ∈ Set.range e := ⟨i,rfl⟩
  rw [Function.comp_apply,fill,dite_eq_left hit,e.injective hit.choose_spec]

theorem outside (e : Fin m ↪ Fin n) (base : Bits n) (x y : Bits m) (i : Fin n)
    (skip : i ∉ Set.range e) : fill e base x i = fill e base y i := by
  rw [fill,fill,dite_eq_right skip,dite_eq_right skip]

def desc {q : ℕ} (i : Fin (2^q)) := List.ofFn ((basis q).symm i)

@[simp] theorem desc_at {q : ℕ} (x : Bits q) : desc (basis q x) = List.ofFn x := by simp [desc]

def put (f : Map) (w : f.width = m) (h : f.span ≤ n) (base : Fin (2^n)) :=
  CircuitWiringInsert.insert (f.wire w h) (fill (f.wire w h) ((basis n).symm base)) (inside _ _)

theorem bit {k : ℕ} (x : Bits k) (i : Fin k) : (List.ofFn x)[i.val]? = some (x i) := by
  simp [i.isLt]

theorem matches_get {x y : Bits m} {a b : Bits n}
    (e : Sync f (List.ofFn x) (List.ofFn y) (List.ofFn a) (List.ofFn b))
    (w : f.width = m) (h : f.span ≤ n) :
    fill (f.wire w h) a x = a ∧ fill (f.wire w h) a y = b := by
  have insideA : a ∘ (f.wire w h) = x := by
    funext i
    exact Option.some.inj ((bit a (f.wire w h i)).symm.trans
      ((e.first i.val (by rw [w]; exact i.isLt)).trans (bit x i)))
  have insideB : b ∘ (f.wire w h) = y := by
    funext i
    exact Option.some.inj ((bit b (f.wire w h i)).symm.trans
      ((e.second i.val (by rw [w]; exact i.isLt)).trans (bit y i)))
  have off (j : Fin n) (hj : j ∉ Set.range (f.wire w h)) : a j = b j := by
    apply Option.some.inj
    refine (bit a j).symm.trans ((e.still j.val ?_).trans (bit b j))
    intro i hi hit
    exact hj ⟨⟨i,w ▸ hi⟩,Fin.ext hit⟩
  constructor
  · funext j
    by_cases yes : j ∈ Set.range (f.wire w h)
    · obtain ⟨i,rfl⟩ := yes
      exact (congrFun (inside _ _ _) i).trans (congrFun insideA i).symm
    · rw [fill,dite_eq_right yes]
  · funext j
    by_cases yes : j ∈ Set.range (f.wire w h)
    · obtain ⟨i,rfl⟩ := yes
      exact (congrFun (inside _ _ _) i).trans (congrFun insideB i).symm
    · rw [fill,dite_eq_right yes,off j yes]

theorem aligned {x y : Fin (2^m)} {a b : Fin (2^n)}
    (e : Sync f (desc x) (desc y) (desc a) (desc b))
    (w : f.width = m) (h : f.span ≤ n) :
    put f w h a x = a ∧ put f w h a y = b := by
  obtain ⟨s,t⟩ := matches_get e w h
  simp only [put,CircuitWiringInsert.insert,Function.Embedding.coeFn_mk,s,t,Equiv.apply_symm_apply,
    and_self]

theorem transfer {x y : Bits m} {a b : Fin (2^n)}
    (e : Sync f (List.ofFn x) (List.ofFn y) (desc a) (desc b))
    (w : f.width = m) (h : f.span ≤ n) (W : Steps m)
    (effect : ∀ z, run W (basis m z) (basis m x) = if z = y then 1 else 0)
    (i : Fin (2^n)) :
    run (rename (f.wire w h) W) i a = if i = b then 1 else 0 := by
  obtain ⟨z,rfl⟩ := (basis n).surjective i
  obtain ⟨u,v⟩ := matches_get e w h
  have R := CircuitWiringInsert.run_column (f.wire w h) (fill (f.wire w h) ((basis n).symm a)) (inside _ _)
    (outside _ _) W x y effect z
  rw [u,v,Equiv.apply_symm_apply] at R
  simpa only [(basis n).eq_symm_apply] using R

theorem run_put (f : Map) (w : f.width = m) (h : f.span ≤ n) (a : Fin (2^n)) (W : Steps m) :
    run (rename (f.wire w h) W) * insert (put f w h a) = insert (put f w h a) * run W :=
  CircuitWiringInsert.run_insert (f.wire w h) (fill _ ((basis n).symm a)) (inside _ _) (outside _ _) W

end

end OwfCommit.CoherentSimulationScatter
