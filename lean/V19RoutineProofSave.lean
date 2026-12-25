import V19RoutineProofCalc

/-! Allocate scratch addresses above a live port and capture the output privately. -/
namespace OwfCommit.V19RoutineProofSave

open V19UniformWordMachine V19StackProofCode V19StackProofBranches V19StackProofUnary
local infixr:62 " ▷ₛ " => V19StackProofCode.seq
open V19StackProofLower
open V19StackProofRoute
open V19RoutineProofFinite V19RoutineProofGrowth
open V19RoutineProofCalc
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {S : Type} {f : S → ℕ} {k : ℕ}

noncomputable def saved (f : S → ℕ) (k : ℕ) (σ : Mem) (τ : Bank S) (w : Word) : Mem :=
  wr (Function.extend f τ σ) k w

theorem saved_read (inj : Function.Injective f) (apart : ∀ a, f a ≠ k)
    (σ : Mem) (τ : Bank S) (w : Word) (a : S) : saved f k σ τ w (f a) = τ a := by
  rw [saved,wr_other _ _ (apart a),inj.extend_apply]

theorem saved_other {i : ℕ} (miss : ¬ ∃ a, f a = i) (ne : i ≠ k)
    (σ : Mem) (τ : Bank S) (w : Word) : saved f k σ τ w i = σ i := by
  rw [saved,wr_other _ _ ne,Function.extend_apply' _ _ _ miss]

theorem saved_routing [DecidableEq S] (inj : Function.Injective f) (apart : ∀ a, f a ≠ k) (σ : Mem) :
    Routing f (some k) (saved f k σ) := by
  refine ⟨saved_read inj apart σ,?_,?_⟩
  · intro τ x i w
    funext j
    by_cases hit : ∃ a, f a = j
    · obtain ⟨a,rfl⟩ := hit
      by_cases eq : a = i
      · rw [eq,wr_self,saved_read inj apart,wr_self]
      · rw [wr_other _ _ (inj.ne eq),saved_read inj apart,saved_read inj apart,wr_other _ _ eq]
    · rw [wr_other _ _ (by exact fun e => hit ⟨i,e.symm⟩)]
      by_cases e : j = k
      · simp [e,saved]
      rw [saved_other hit e,saved_other hit e]
  · intro τ x b
    simp [saved]

def locate {m : ℕ} (s k : ℕ) (i : Fin (m+1)) : ℕ := if i = 0 then s else k + i.val

variable {s m : ℕ} (lt : s < k)

include lt in
theorem inj_locate : Function.Injective (locate (m := m) s k) := by
  intro i j h
  simp only [locate,Fin.ext_iff,Fin.val_zero] at h
  apply Fin.ext
  split_ifs at h <;> omega

include lt in
theorem apart (i : Fin (m+1)) : locate s k i ≠ k := by
  simp only [locate,Fin.ext_iff,Fin.val_zero]
  split <;> omega

include lt in
theorem initial {σ : Mem} {u : Word} (src : σ s = u) (free : Vacant σ k) :
    saved (locate (m := m) s k) k σ (init 0 u) [] = σ := by
  funext i
  by_cases hit : ∃ a : Fin (m+1), locate s k a = i
  · obtain ⟨a,rfl⟩ := hit
    rw [saved_read (inj_locate lt) (apart lt)]
    by_cases e : a = 0
    · simp [e,locate,init,src]
    · simp [e,locate,init,free (k+a.val) (by omega)]
  by_cases e : i = k
  · rw [e,saved,wr_self,free _ le_rfl]
  exact saved_other hit e σ _ _

end OwfCommit.V19RoutineProofSave
