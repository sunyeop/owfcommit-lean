import OwfCommit.Machines.WordAlgorithms.Save
import OwfCommit.Machines.WordAlgorithms.Flush

/-! Call a successful machine as a reusable subroutine, restoring every temporary stack. -/
namespace OwfCommit.WordAlgorithmInvoke

open UniformWordMachine StackProgramCode StackProgramBranches StackProgramUnary
local infixr:62 " ▷ₛ " => StackProgramCode.seq
open StackProgramLower
open StackProgramRoute
open WordAlgorithmFinite WordAlgorithmGrowth
open WordAlgorithmCalc WordAlgorithmMove StackProgramCompose
open WordAlgorithmSave WordAlgorithmFlush StackProgramEmbed
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def footprint (m s k : ℕ) := (List.finRange (m+1)).map (locate s k)

theorem mem_footprint {m s k j : ℕ} :
    j ∈ footprint m s k ↔ ∃ i : Fin (m+1), locate s k i = j := by
  simp [footprint]

def invoke (P : Program) (s k : ℕ) : Proc :=
  route (locate s k) (some k) (embed P) ▷ₛ
    flush (footprint P.extraStacks s k) ▷ₛ reverseOnto k s

theorem cleared {s k : ℕ} (lt : s < k) {σ : Mem} (free : Vacant σ k)
    {m : ℕ} {τ : Bank (Fin (m+1))} {n : ℕ} (size : ∀ i, (τ i).length ≤ n) (w : Word) :
    Runs (flush (footprint m s k)) (saved (locate s k) k σ τ w) (wr (wr σ s []) k w)
      [] ((m+1)*(2*n+1)+1) := by
  have len : (footprint m s k).length = m+1 := by simp [footprint]
  apply Runs.weaken (k := (footprint m s k).length*(2*n+1)+1) _ (by rw [len])

  apply flush_run
  · intro i hi
    obtain ⟨j,rfl⟩ := mem_footprint.mp hi
    rw [saved_read (inj_locate lt) (apart lt)]
    exact size j
  · intro i hi
    obtain ⟨j,rfl⟩ := mem_footprint.mp hi
    rw [wr_other _ _ (apart lt j)]
    by_cases e : j = 0
    · simp [e,locate]
    · have h : s < k+j.val := by omega
      simp [locate,e,ne_of_gt h,free (k+j.val) (by omega)]
  · intro i hi
    rw [mem_footprint] at hi
    have is : i ≠ s := fun e => hi ⟨0,by simp [locate,e]⟩
    by_cases ik : i = k
    · simp [ik,saved]
    rw [saved_other hi ik,wr_other _ _ ik,wr_other _ _ is]

def invokeCost (P : Program) (n f : ℕ) :=
  f+((P.extraStacks+1)*(2*(n+f)+1)+1+(2*f+1))

theorem invoke_run {s k n : ℕ} (lt : s < k) {σ : Mem} {u : Word}
    (src : σ s = u) (free : Vacant σ k) {P : Program} {a : Result}
    (h : P.run n u = some a) :
    Runs (invoke P s k) σ (wr σ s a.output) [] (invokeCost P u.length n) := by
  obtain ⟨τ,b⟩ := run_embed P h
  obtain ⟨la,ka⟩ := P.run_bounds h
  have size (i) : (τ i).length ≤ u.length+n := by
    have l := stack_le b i
    simp only [init] at l
    split at l
    · omega
    · rw [List.length_nil] at l
      omega
  have go := routed_run (saved_routing (f := locate s k) (inj_locate lt) (apart lt) σ) b []
  rw [initial lt src free,List.append_nil] at go
  have wipe := cleared lt free size a.output.reverse
  have back := reverse_run (σ := wr (wr σ s []) k a.output.reverse) (ne_of_gt lt) (wr_self ..)
  rw [wr_twice,wr_comm _ (ne_of_lt lt) [] [],same_empty (free _ le_rfl),
    wr_other _ _ (ne_of_lt lt),wr_self,List.append_nil,List.reverse_reverse,wr_twice,
    List.length_reverse] at back
  apply (go.thenDo (wipe.thenDo back)).weaken
  unfold invokeCost
  omega

theorem computes {X : Type} {r n : X → ℕ} {u v : X → Word} (M : Machine)
    (input : Fits r u) (size : Poly r n) (ok : ∀ x, Outputs M (n x) (u x) (v x)) :
    Computes r u v := by
  have F := size.fuel M
  have cost : Poly r (fun x => invokeCost M.program (u x).length (M.fuel (n x))) :=
    F.add ((((const r (M.program.extraStacks+1)).mul
      (((const r 2).mul (Poly.add input F)).add (const r 1))).add (const r 1)).add
        (((const r 2).mul F).add (const r 1)))
  refine ⟨_,cost,fun s k lt => ⟨invoke M.program s k,?_⟩⟩
  intro x σ src free
  obtain ⟨a,h,e⟩ := ok x
  rw [← e]
  exact invoke_run lt src free h

end OwfCommit.WordAlgorithmInvoke
