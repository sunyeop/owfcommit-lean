import OwfCommit.Circuits.RowSynthesis.Walsh

/-! Address arithmetic for nested physical registers. The same
per-bit law works for a field inside either side of a concatenation. -/
namespace OwfCommit.RowSynthesisWiring

open RowSynthesisWalsh
open scoped Classical

variable {a b n : ℕ}

theorem left_update (u : Bits a) (v : Bits b) (i : Fin a) (x : Bool) :
    Fin.append (Function.update u i x) v = Function.update (Fin.append u v) (Fin.castAdd b i) x := by
  funext j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · by_cases h : k = i
    · simp [h]
    · have ne : Fin.castAdd b k ≠ Fin.castAdd b i := fun eq => h (Fin.ext (congrArg (@Fin.val (a+b)) eq))
      simp [ne,h]
  · have ne : Fin.natAdd a k ≠ Fin.castAdd b i := by
      intro eq
      have h := congrArg Fin.val eq
      simp at h
      omega
    simp [ne]

theorem right_update (u : Bits a) (v : Bits b) (i : Fin b) (x : Bool) :
    Fin.append u (Function.update v i x) = Function.update (Fin.append u v) (Fin.natAdd a i) x := by
  funext j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · have ne : Fin.castAdd b k ≠ Fin.natAdd a i := by
      intro eq
      have h := congrArg Fin.val eq
      simp at h
      omega
    simp [ne]
  · by_cases h : k = i
    · simp [h]
    · have ne : Fin.natAdd a k ≠ Fin.natAdd a i := by
        intro eq
        have e := congrArg Fin.val eq
        exact h (Fin.ext (Nat.add_left_cancel e))
      simp [ne,h]

theorem left {f : Fin n → Fin a} {e : Bits n → Bits a}
    (h : Field f e) (v : Bits b) :
    Field (fun i => Fin.castAdd b (f i)) (fun x => Fin.append (e x) v) := by
  intro x i z
  dsimp only
  rw [h x i z,left_update]

theorem right {f : Fin n → Fin b} {e : Bits n → Bits b}
    (h : Field f e) (u : Bits a) :
    Field (fun i => Fin.natAdd a (f i)) (fun x => Fin.append u (e x)) := by
  intro x i z
  dsimp only
  rw [h x i z,right_update]

theorem base : Field (fun i : Fin n => i) (fun x => x) := fun _ _ _ => rfl

theorem compose {f : Fin n → Fin a} {e : Bits n → Bits a}
    {g : Fin a → Fin b} {d : Bits a → Bits b} (u : Field f e) (v : Field g d) :
    Field (fun i => g (f i)) (fun x => d (e x)) := by
  intro x i y
  dsimp only
  rw [u x i y,v (e x) (f i) y]

theorem point {f : Fin n → Fin a} {e : Bits n → Bits a}
    (u : Field f e) (i : Fin n) (h : Bits n) (x b : Bool) :
    e (Function.update h i b) =
      Function.update (e (Function.update h i x)) (f i) b := by
  rw [← u (Function.update h i x) i b,Function.update_idem]

theorem right_inj {x y : Bits a} {v w : Bits b} (h : Fin.append x v = Fin.append y w) :
    x = y ∧ v = w := by
  constructor
  · funext i
    simpa using congrFun h (Fin.castAdd b i)
  · funext i
    simpa using congrFun h (Fin.natAdd a i)

end OwfCommit.RowSynthesisWiring
