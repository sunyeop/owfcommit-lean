import OwfCommit.Machines.WordAlgorithms.Growth
import OwfCommit.Machines.WordAlgorithms.Finite

/-! Reusable local routines with disjoint scratch registers and a polynomial clock. -/
namespace OwfCommit.WordAlgorithmCalc

open UniformWordMachine StackProgramCode StackProgramBranches StackProgramUnary
local infixr:62 " ▷ₛ " => StackProgramCode.seq
open StackProgramLower
open StackProgramRoute
open WordAlgorithmFinite WordAlgorithmGrowth
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

abbrev Mem := Bank ℕ
abbrev Proc := Block ℕ

def Vacant (σ : Mem) (k : ℕ) : Prop := ∀ i, k ≤ i → σ i = []

variable {σ : Mem} {k i : ℕ} {X Y : Type}

theorem Vacant.after (h : Vacant σ k) (le : k ≤ i) : Vacant σ i :=
  fun j l => h j (le.trans l)

theorem Vacant.write (h : Vacant σ k) (lt : i < k) (w : Word) : Vacant (wr σ i w) k := by
  intro j hj
  rw [wr_other _ _ (by omega : j ≠ i),h j hj]

theorem Vacant.push (h : Vacant σ k) (w : Word) : Vacant (wr σ k w) (k+1) :=
  (h.after (Nat.le_succ k)).write (by omega) _

/-- All registers below the fresh range are preserved except for the one
specified port. The whole scratch range is restored to its initial state. -/
def Action (u v : X → Word) (t : X → ℕ) : Prop :=
  ∀ s k : ℕ, s < k → ∃ B : Proc, ∀ x σ, σ s = u x → Vacant σ k →
    Runs B σ (wr σ s (v x)) [] (t x)

def Computes (r : X → ℕ) (u v : X → Word) : Prop :=
  ∃ t, Poly r t ∧ Action u v t

def Fits (r : X → ℕ) (u : X → Word) := Poly r (fun x => (u x).length)

variable {r r' t t' : X → ℕ} {u v w : X → Word}

theorem Action.seq (a : Action u v t) (b : Action v w t') :
    Action u w (fun x => t x + t' x) := by
  intro s k lt
  obtain ⟨A,hA⟩ := a s k lt
  obtain ⟨B,hB⟩ := b s k lt
  refine ⟨A ▷ₛ B,?_⟩
  intro x σ src free
  have go := (hA x σ src free).thenDo (hB x _ (wr_self ..) (free.write lt _))
  rwa [wr_twice] at go

theorem Computes.seq (a : Computes r u v) (b : Computes r v w) : Computes r u w := by
  obtain ⟨t,p,g⟩ := a
  obtain ⟨t',q,h⟩ := b
  exact ⟨_,p.add q,g.seq h⟩

theorem identity (r : X → ℕ) (u : X → Word) : Computes r u u := by
  refine ⟨_,const r 1,fun s k _ => ⟨idle ℕ,?_⟩⟩
  intro x σ src _
  rw [← src,wr_source]
  exact idle_run σ

theorem Computes.change (a : Computes r u v) (hu : ∀ x, u x = w x) :
    Computes r w v := (funext hu : u = w) ▸ a

theorem Computes.output (a : Computes r u v) (hv : ∀ x, v x = w x) :
    Computes r u w := (funext hv : v = w) ▸ a

theorem Computes.raise (a : Computes r u v) (p : Poly r' r) : Computes r' u v := by
  obtain ⟨t,h,c⟩ := a
  exact ⟨_,h.raise p,c⟩

theorem Computes.restrict (a : Computes r u v) (f : Y → X) :
    Computes (fun y => r (f y)) (fun y => u (f y)) (fun y => v (f y)) := by
  obtain ⟨t,h,c⟩ := a
  refine ⟨_,h.restrict f,?_⟩
  intro s k lt
  obtain ⟨B,p⟩ := c s k lt
  exact ⟨B,fun y => p (f y)⟩

theorem Computes.compose {R : Y → ℕ} {a b : Y → Word} {f : X → Y}
    (first : Computes r u (fun x => a (f x))) (second : Computes R a b)
    (p : Poly r (fun x => R (f x))) :
    Computes r u (fun x => b (f x)) :=
  first.seq ((second.restrict f).raise p)

end OwfCommit.WordAlgorithmCalc
