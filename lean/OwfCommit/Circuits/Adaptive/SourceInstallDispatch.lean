import OwfCommit.Machines.StackPrograms.Compose
import OwfCommit.Machines.WordAlgorithms.Finite
import OwfCommit.Machines.WordAlgorithms.Growth

/-!
# Dispatch on the two leading bits without scanning a query

The selected program starts with its original input and empty auxiliary
stacks. The dispatcher reads and restores the two bits in four steps.
The clock is polynomial in the public parameter even for arbitrary tails.
-/
namespace OwfCommit.CircuitAdaptiveSource

open UniformWordMachine (Machine Program)
open StackProgramCode StackProgramBranches StackProgramUnary
open StackProgramLower (init)
open StackProgramRoute (route Routing routed_run)
open StackProgramEmbed (embed run_embed)
open StackProgramCompose (Outputs)
open WordAlgorithmGrowth
local infixr:62 " ▷ₛ " => StackProgramCode.seq

set_option backward.isDefEq.respectTransparency false

private def pad {m : ℕ} (σ : Bank (Fin (m+1))) (_ : Word) : Bank ℕ :=
  fun i => if h : i < m+1 then σ ⟨i,h⟩ else []

private theorem relocate (m : ℕ) : Routing Fin.val none (pad (m := m)) := by
  constructor
  · intro σ x i
    simp [pad,i.isLt]
  · intro σ x i w
    funext j
    by_cases eq : j = i.val
    · subst j
      simp [pad,i.isLt]
    rw [wr_other _ _ eq]
    by_cases lt : j < m+1
    · have diff : (⟨j,lt⟩ : Fin (m+1)) ≠ i := fun e => eq (congrArg Fin.val e)
      simp [pad,lt,diff]
    simp [pad,lt]
  · intros
    rfl

private def liftProgram (M : Machine) : Block ℕ :=
  route Fin.val none (embed M.program)

private theorem lifted {M : Machine} {n : ℕ} {w v : Word} (h : Outputs M n w v) :
    ∃ τ, Runs (liftProgram M) (init 0 w) τ v (M.fuel n) := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨σ,r⟩ := run_embed M.program ha
  have sim := routed_run (relocate _) (r.weaken (M.run_bounds ha).2) []
  have start : pad (m := M.program.extraStacks) (init 0 w) [] = init 0 w := by
    funext j
    by_cases z : j = 0
    · simp [pad,z,init]
    by_cases lt : j < M.program.extraStacks+1 <;> simp [pad,lt,init,Fin.ext_iff,z]
  rw [start] at sim
  exact ⟨_,sim⟩

private def switch (A B : Machine) : Block ℕ :=
  branch 0 fun x => branch 0 fun y =>
    put 0 (y.getD false) ▷ₛ put 0 (x.getD false) ▷ₛ
      liftProgram (if [x.getD false,y.getD false] = [false,false] then A else B)

private theorem reset (u v : Word) : Function.update (init (0 : ℕ) u) 0 v = init 0 v := by
  funext i
  by_cases e : i = 0 <;> simp [e,init]

private theorem restore (b : Bool) (w : Word) :
    Runs (put (0 : ℕ) b) (init 0 w) (init 0 (b::w)) [] 1 := by
  have r := put_run (init (0 : ℕ) w) 0 b
  rw [reset] at r
  exact r

private theorem switched (A B : Machine) (x y : Bool) (w v : Word) (τ : Bank ℕ) (k : ℕ)
    (run : Runs (liftProgram (if [x,y] = [false,false] then A else B))
      (init 0 (x::y::w)) τ v k) :
    Runs (switch A B) (init 0 (x::y::w)) τ v (1+(1+k)+1+1) := by
  unfold switch
  refine branch_pop (b := x) (a := y::w) ?_ ?_
  · rfl
  rw [reset]
  refine branch_pop (b := y) (a := w) ?_ ?_
  · rfl
  rw [reset]
  exact (restore y w).thenDo ((restore x (y::w)).thenDo run)

/-- A single uniform machine suffices for all successful queries of the
selected branch. The unselected program never has to run on the query. -/
theorem dispatch (A B : Machine) :
    ∃ D : Machine, ∀ n (w v : Word), 2 ≤ w.length →
      Outputs (if w.take 2 = [false,false] then A else B) n w v → Outputs D n w v := by
  obtain ⟨c,k,bound⟩ := (((self id).fuel A).add ((self id).fuel B)).add (const id 5)
  obtain ⟨P,lower⟩ := WordAlgorithmFinite.lower_nat (switch A B)
  refine ⟨⟨P,c,k⟩,?_⟩
  rintro n (_|⟨x,_|⟨y,w⟩⟩) v len h
  · simp at len
  · simp at len
  let M := if [x,y] = [false,false] then A else B
  obtain ⟨τ,r⟩ := lifted (M := M) h
  obtain ⟨a,ok,ans⟩ := lower (switched A B x y w v τ (M.fuel n) r)
  refine ⟨a,Program.run_more_fuel _ ok ?_,ans⟩
  apply le_trans _ (bound n)
  change _ ≤ A.fuel n + B.fuel n + 5
  unfold M
  split <;> omega

end OwfCommit.CircuitAdaptiveSource
