import OwfCommit.Machines.StackPrograms.Route

/-! Only stack indices occurring in the finite instruction table have to be allocated. -/
namespace OwfCommit.WordAlgorithmFinite

open UniformWordMachine StackProgramCode StackProgramBranches StackProgramUnary
local infixr:62 " ▷ₛ " => StackProgramCode.seq
open StackProgramLower
open StackProgramRoute
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {L : Type}

def address : Op ℕ L → ℕ
  | .put s _ _ | .read s _ => s
  | _ => 0

def limit (n i : ℕ) : Fin (n+1) := ⟨min i n, by omega⟩

def narrow (n : ℕ) (σ : Bank ℕ) : Bank (Fin (n+1)) := fun i => σ i.val

theorem narrow_wr {i n : ℕ} (le : i ≤ n) (σ : Bank ℕ) (w : Word) :
    Function.update (narrow n σ) (limit n i) w = narrow n (Function.update σ i w) := by
  funext j
  simp only [narrow,limit,Function.update_apply,Fin.ext_iff,min_eq_left le]

theorem narrow_step {n : ℕ} (op : Op ℕ L) (le : address op ≤ n) (σ : Bank ℕ) :
    let a := op.act σ
    (routeOp (limit n) none op).act (narrow n σ) = (a.1,narrow n a.2.1,a.2.2) := by
  cases op with
  | put i b j =>
    change i ≤ n at le
    have get : narrow n σ (limit n i) = σ i := by simp [narrow,limit,le]
    simp only [routeOp,Op.act,get,narrow_wr le]
  | read i next =>
    change i ≤ n at le
    have get : narrow n σ (limit n i) = σ i := by simp [narrow,limit,le]
    simp only [routeOp,Op.act,get]
    cases σ i <;> simp only [narrow_wr le]
  | _ => rfl

variable {B : Block ℕ} {n : ℕ}

theorem narrow_path (le : ∀ i, address (B.table i) ≤ n)
    {i : Option B.PC} {σ τ : Bank ℕ} {w : Word} {k : ℕ} (p : Path B i σ τ w k) :
    Path (route (limit n) none B) i (narrow n σ) (narrow n τ) w k := by
  induction p with
  | done => exact .done _
  | @more i j σ τ υ bits out k head tail ih =>
    have a := narrow_step _ (le i) σ
    rw [head] at a
    exact .more a ih

/-- The maximum stack address is taken over the finite table, independently
of input size. No unbounded random access is needed. -/
theorem lower_nat (B : Block ℕ) : ∃ P : Program, ∀ {u v : Word} {τ : Bank ℕ} {k : ℕ},
    Runs B (init 0 u) τ v k → ∃ a, P.run (k+1) u = some a ∧ a.output = v := by
  classical
  let _ := Fintype.ofFinite B.PC
  let n := Finset.univ.sup (fun i => address (B.table i))
  have le (i) : address (B.table i) ≤ n :=
    Finset.le_sup (f := fun j => address (B.table j)) (Finset.mem_univ i)
  obtain ⟨P,h⟩ := StackProgramLower.compile (route (limit n) none B) 0
  refine ⟨P,?_⟩
  rintro u v τ k ⟨l,t,p⟩
  have r := narrow_path le p
  have start : narrow n (init 0 u) = init 0 u := by
    funext i
    simp only [narrow,init,Fin.ext_iff,Fin.val_zero]
  rw [start] at r
  exact h (σ := narrow n τ) ⟨l,t,r⟩

end OwfCommit.WordAlgorithmFinite
