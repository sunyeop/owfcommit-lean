import OwfCommit.Machines.UniformWordMachine

/-! Polynomial bounds indexed by a public size, also for restricted input domains. -/
namespace OwfCommit.WordAlgorithmGrowth


set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X Y : Type}

def Poly (r f : X → ℕ) : Prop := ∃ c k : ℕ, ∀ x, f x ≤ c*(r x+1)^k

variable {r f g : X → ℕ}

theorem Poly.mono (p : Poly r f) (le : ∀ x, g x ≤ f x) : Poly r g := by
  obtain ⟨c,k,h⟩ := p
  exact ⟨c,k,fun x => (le x).trans (h x)⟩

theorem self (r : X → ℕ) : Poly r r := ⟨1,1,by simp⟩
theorem const (r : X → ℕ) (c : ℕ) : Poly r (fun _ => c) := ⟨c,0,by simp⟩

theorem Poly.add (p : Poly r f) (q : Poly r g) : Poly r (fun x => f x + g x) := by
  obtain ⟨a,i,ha⟩ := p
  obtain ⟨b,j,hb⟩ := q
  refine ⟨a+b,i+j,fun x => ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add ((ha x).trans (Nat.mul_le_mul_left a
    (Nat.pow_le_pow_right (by omega) (by omega)))) ((hb x).trans (Nat.mul_le_mul_left b
    (Nat.pow_le_pow_right (by omega) (by omega))))

theorem Poly.mul (p : Poly r f) (q : Poly r g) : Poly r (fun x => f x * g x) := by
  obtain ⟨a,i,ha⟩ := p
  obtain ⟨b,j,hb⟩ := q
  refine ⟨a*b,i+j,fun x => (Nat.mul_le_mul (ha x) (hb x)).trans_eq ?_⟩
  rw [pow_add]
  ring

theorem Poly.pow (p : Poly r f) (k : ℕ) : Poly r (fun x => f x ^ k) := by
  obtain ⟨a,i,ha⟩ := p
  refine ⟨a^k,i*k,fun x => (Nat.pow_le_pow_left (ha x) k).trans_eq ?_⟩
  rw [mul_pow,pow_mul]

theorem Poly.compose {R F : Y → ℕ} (p : Poly R F) {a : X → Y}
    (q : Poly r (fun x => R (a x))) : Poly r (fun x => F (a x)) := by
  obtain ⟨c,k,h⟩ := p
  exact ((const r c).mul ((q.add (const r 1)).pow k)).mono fun x => h (a x)

theorem Poly.raise (p : Poly f g) (q : Poly r f) : Poly r g :=
  p.compose (a := id) q

theorem Poly.restrict (p : Poly r f) (a : Y → X) :
    Poly (fun y => r (a y)) (fun y => f (a y)) := by
  obtain ⟨c,k,h⟩ := p
  exact ⟨c,k,fun y => h (a y)⟩

theorem Poly.fuel (p : Poly r f) (M : UniformWordMachine.Machine) :
    Poly r (fun x => M.fuel (f x)) :=
  (const r M.coefficient).mul ((p.add (const r 1)).pow M.degree)

end OwfCommit.WordAlgorithmGrowth
