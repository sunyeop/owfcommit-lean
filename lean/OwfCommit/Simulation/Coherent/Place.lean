import OwfCommit.Circuits.Wiring.Insert
import OwfCommit.Simulation.VerifierInput.Walk

/-! Describe disjoint consecutive segments by the number of wires skipped and used. Prove both the visible coordinates and the invariant spectators. -/
namespace OwfCommit.CoherentSimulationPlace

open ClassicalInteraction Matrix SimulatorCost FiniteGateSet
open VerifierInputWalk (Steps)
open StackProgramCode (Word)
open CircuitWiring (rename)
open ProverResponseLaw (insert)
open scoped Classical
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

inductive Map where
  | stop
  | skip (n : ℕ) (tail : Map)
  | use (n : ℕ) (tail : Map)

def Map.width : Map → ℕ
  | .stop => 0
  | .skip _ f => f.width
  | .use n f => n + f.width

def Map.span : Map → ℕ
  | .stop => 0
  | .skip n f => n + f.span
  | .use n f => n + f.span

def Map.pos : Map → ℕ → ℕ
  | .stop,i => i
  | .skip n f,i => n + f.pos i
  | .use n f,i => if i < n then i else n + f.pos (i-n)

theorem Map.strict (f : Map) : StrictMono f.pos := by
  induction f with
  | stop => exact fun _ _ h => h
  | skip n f ih => exact fun _ _ h => Nat.add_lt_add_left (ih h) n
  | use n f ih =>
    intro a b lt
    simp only [pos]
    split_ifs
    · exact lt
    · omega
    · omega
    · exact Nat.add_lt_add_left (ih (by omega)) n

theorem Map.fits (f : Map) {i : ℕ} (lt : i < f.width) : f.pos i < f.span := by
  induction f generalizing i with
  | stop => simp [width] at lt
  | skip n f ih => exact Nat.add_lt_add_left (ih lt) n
  | use n f ih =>
    rw [pos,span]
    rw [width] at lt
    split
    · omega
    · exact Nat.add_lt_add_left (ih (by omega)) n

def Map.wire (f : Map) {m n : ℕ} (w : f.width = m) (h : f.span ≤ n) : Fin m ↪ Fin n where
  toFun i := ⟨f.pos i.val,(f.fits (w.symm ▸ i.isLt)).trans_le h⟩
  inj' := fun _ _ e => Fin.ext (f.strict.injective (congrArg Fin.val e))

structure Sync (f : Map) (x y a b : Word) : Prop where
  first : ∀ i < f.width, a[f.pos i]? = x[i]?
  second : ∀ i < f.width, b[f.pos i]? = y[i]?
  still : ∀ j : ℕ, (∀ i < f.width, f.pos i ≠ j) → a[j]? = b[j]?

variable {f : Map} {x y a b : Word} {m n : ℕ}

theorem finish (v : Word) : Sync .stop [] [] v v :=
  ⟨by simp [Map.width],by simp [Map.width],fun _ _ => rfl⟩

theorem Sync.gap (t : Sync f x y a b) (w : Word) {n : ℕ} (len : w.length = n) :
    Sync (.skip n f) x y (w ++ a) (w ++ b) := by
  subst n
  refine ⟨fun i h => ?_,fun i h => ?_,fun j outside => ?_⟩
  · rw [Map.pos,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,t.first i h]
  · rw [Map.pos,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,t.second i h]
  · by_cases hj : j < w.length
    · rw [List.getElem?_append_left hj,List.getElem?_append_left hj]
    · rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)]
      apply t.still
      intro i hi
      have ne := outside i hi
      rw [Map.pos] at ne
      omega

theorem Sync.part (t : Sync f x y a b) (u v : Word) (hu : u.length = n) (hv : v.length = n) :
    Sync (.use n f) (u ++ x) (v ++ y) (u ++ a) (v ++ b) := by
  refine ⟨fun i h => ?_,fun i h => ?_,fun j outside => ?_⟩
  · rw [Map.width] at h
    rw [Map.pos]
    split
    · rw [List.getElem?_append_left (by omega),List.getElem?_append_left (by omega)]
    · rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),hu,
        Nat.add_sub_cancel_left,t.first _ (by omega)]
  · rw [Map.width] at h
    rw [Map.pos]
    split
    · rw [List.getElem?_append_left (by omega),List.getElem?_append_left (by omega)]
    · rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),hv,
        Nat.add_sub_cancel_left,t.second _ (by omega)]
  · have hj : n ≤ j := by
      by_contra! lt
      exact outside j (by rw [Map.width]; omega) (by rw [Map.pos,ite_eq_left lt])
    rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),hu,hv]
    apply t.still
    intro i hi
    have ne := outside (n+i) (by rw [Map.width]; omega)
    rw [Map.pos,ite_eq_right (by omega),Nat.add_sub_cancel_left] at ne
    omega

end OwfCommit.CoherentSimulationPlace
