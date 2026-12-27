import OwfCommit.Extraction.CHV.RetainAncilla

/-! A subsequent oracle may choose its gates from a retained classical
record. If it leaves that record in place, tracing it out at the end is
equivalent to running each diagonal block on its own unnormalized input.
The data basis may include an arbitrary untouched reference. -/
namespace OwfCommit.CHVHistoryTrace
open Matrix
open scoped Classical
noncomputable section

variable {A H J : Type} [Fintype A] [Fintype H] [DecidableEq H] [Fintype J]
abbrev Block (A : Type) := Matrix A A ℂ
def sector (ρ : Block (A × H)) (h : H) : Block A := ρ.submatrix (fun i => (i,h)) (fun i => (i,h))
def traceHistory (ρ : Block (A × H)) : Block A := ∑ h, sector ρ h

private theorem left_entry (G : H → Block A) (ρ : Block (A × H)) (i j : A) (h s : H) :
    (blockDiagonal G * ρ) (i,h) (j,s) = ∑ a, G h i a * ρ (a,h) (j,s) := by
  simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.blockDiagonal,ite_mul]

private theorem right_entry (G : H → Block A) (ρ : Block (A × H)) (i j : A) (h s : H) :
    (ρ * (blockDiagonal G)ᴴ) (i,h) (j,s) = ∑ a, ρ (i,h) (a,s) * star (G s j a) := by
  simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.conjTranspose_apply,Matrix.blockDiagonal,
    apply_ite]

theorem sector_action (G : H → Block A) (ρ : Block (A × H)) (h : H) :
    sector (blockDiagonal G * ρ * (blockDiagonal G)ᴴ) h = G h * sector ρ h * (G h)ᴴ := by
  ext i j
  change ((blockDiagonal G * ρ) * (blockDiagonal G)ᴴ) (i,h) (j,h) = _
  rw [right_entry]
  simp_rw [left_entry G ρ i _ h h]
  rfl

def applyControlled (steps : J → H → Block A) (ρ : Block (A × H)) : Block (A × H) :=
  ∑ j, blockDiagonal (steps j) * ρ * (blockDiagonal (steps j))ᴴ

def applySector (steps : J → H → Block A) (h : H) (ρ : Block A) : Block A :=
  ∑ j, steps j h * ρ * (steps j h)ᴴ

theorem sector_controlled (steps : J → H → Block A) (ρ : Block (A × H)) (h : H) :
    sector (applyControlled steps ρ) h = applySector steps h (sector ρ h) := by
  unfold sector applyControlled applySector
  ext i k
  simp only [Matrix.submatrix_apply,Matrix.sum_apply]
  exact Finset.sum_congr rfl (fun j _ => congrFun (congrFun (sector_action (steps j) ρ h) i) k)

theorem trace_controlled (steps : J → H → Block A) (ρ : Block (A × H)) :
    traceHistory (applyControlled steps ρ) = ∑ h, applySector steps h (sector ρ h) := by
  simp only [traceHistory,sector_controlled]

/-- An arbitrary number of later controlled stages cannot recover
coherences between different past fine records in the final marginal. -/
theorem trace_continuation (steps : List (J → H → Block A)) (ρ : Block (A × H)) :
    traceHistory (steps.foldl (fun σ gate => applyControlled gate σ) ρ) =
      ∑ h, steps.foldl (fun σ gate => applySector gate h σ) (sector ρ h) := by
  induction steps generalizing ρ with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.foldl_cons,ih,sector_controlled]

/-- A finite tree of publicly measured outcomes. Later gates and the
terminal acceptance test can depend on all intervening outcomes. -/
inductive Continuation (A H O J : Type) where
  | terminal (keep : H → Block A)
  | measure (kraus : O → J → H → Block A) (next : O → Continuation A H O J)

variable {O : Type} [Fintype O]

def globalResult : Continuation A H O J → Block (A × H) → Block (A × H)
  | .terminal keep, ρ => blockDiagonal keep * ρ * (blockDiagonal keep)ᴴ
  | .measure gates next, ρ => ∑ o, globalResult (next o) (applyControlled (gates o) ρ)

def localResult (h : H) : Continuation A H O J → Block A → Block A
  | .terminal keep, ρ => keep h * ρ * (keep h)ᴴ
  | .measure gates next, ρ => ∑ o, localResult h (next o) (applySector (gates o) h ρ)

omit [Fintype A] [Fintype H] [DecidableEq H] in
private theorem sector_sum (p : O → Block (A × H)) (h : H) :
    sector (∑ o, p o) h = ∑ o, sector (p o) h := by
  ext i j
  simp [sector,Matrix.sum_apply]

theorem adaptive_sector (tree : Continuation A H O J) (ρ : Block (A × H)) (h : H) :
    sector (globalResult tree ρ) h = localResult h tree (sector ρ h) := by
  induction tree generalizing ρ with
  | terminal keep => exact sector_action keep ρ h
  | measure gates next ih =>
    simp only [globalResult,localResult,sector_sum,ih,sector_controlled]

/-- The accepted terminal marginal is unchanged when the old record is
measured at its completed boundary, including with outcome-dependent aborts. -/
theorem adaptive_marginal (tree : Continuation A H O J) (ρ : Block (A × H)) :
    traceHistory (globalResult tree ρ) = ∑ h, localResult h tree (sector ρ h) := by
  simp only [traceHistory,adaptive_sector]

end
end OwfCommit.CHVHistoryTrace
