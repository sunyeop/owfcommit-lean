import OwfCommit.Circuits.RowOperators.Columns

/-! Controlling the native preparation on the nonblank branch preserves
the idle input. Every nonzero initialized row has its mark set. -/
namespace OwfCommit.RowOperatorPrepare

open Matrix ClassicalInteraction SimulatorCost HeavyParentInstrument
open VerifierInputWalk (Steps)
open OpeningNativeControl (encoding initialized)
open RowOperatorSpec (Setup data blank)
open RowOperatorMark (marked enabled)
open RowOperatorColumns (rail difference)
open CHVFullSpaceNode (gate initRegister layout gate_initialized)
open CHVQueryExecution (origin)
open CHVQueryReflection (columns)
open ProverResponseLaw (insert)
open private OwfCommit.NativeResponseSectors.insert_gram from OwfCommit.Extraction.NativeResponseSectors
open private OwfCommit.CHVQueryExecution.includeBasis from OwfCommit.Extraction.CHV.QueryExecution
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

variable {p k w d n m t : ℕ} {Q : Type} {P : Bits w → Program (Option (Bool × Q)) d}

theorem compose (A : Fin n ↪ Fin m) (B : Fin m ↪ Fin t) :
    insert B * insert A = insert (A.trans B) := by
  ext i j : 1
  simp [Matrix.mul_apply,ProverResponseLaw.insert,mul_ite]

variable (S : Setup P p k)
local notation "D" => CHVFullSpaceNode.dim P
local notation "J" => initRegister P
local notation "F[" h "]" => insert (marked S h)
local notation "A[" h "," b "]" => insert (rail S.dim k h b)

def prepare : Steps (p+k+w+2) := OpeningNativeControl.word S.init

def fresh (P : Bits w → Program (Option (Bool × Q)) d) :
    Fin d ↪ Fin (CHVFullSpaceNode.dim P) where
  toFun i := layout P (i,none)
  inj' _ _ h := congrArg Prod.fst ((layout P).injective h)

theorem initial : J = insert (fresh P) := by
  ext i j : 1
  obtain ⟨x,rfl⟩ := (layout P).surjective i
  simp [initRegister,origin,OwfCommit.CHVQueryExecution.includeBasis,ProverResponseLaw.insert,fresh]

theorem start (h : Bits w) : F[h] * J = A[h,false] := by
  rw [initial,compose]
  apply congrArg ProverResponseLaw.insert
  ext i
  simp [fresh,marked,enabled,data,rail,blank,S.nil]

theorem fixes (h : Bits w) : run (prepare S) * A[h,false] = A[h,false] := by
  rw [prepare,rail,← compose,← Matrix.mul_assoc,initialized]
  simp

theorem blank_zero (h : Bits w) (i : Fin D) (j : Fin d) (no : enabled P i = false) :
    (gate P h * J) i j = 0 := by
  obtain ⟨⟨a,s⟩,rfl⟩ := (layout P).surjective i
  have z : s = none := by simpa [enabled] using no
  subst s
  exact CHVFullSpaceNode.initializedEntry P h a j none

theorem prepared (h : Bits w) :
    run (prepare S) * A[h,true] = F[h] * (gate P h * J) := by
  rw [prepare,rail,← compose,← Matrix.mul_assoc,initialized,ite_eq_left rfl,
    Matrix.mul_assoc,S.prepared,← Matrix.mul_assoc,compose]
  ext i j : 1
  rw [Matrix.mul_apply,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro a _
  cases e : enabled P a with
  | false => rw [blank_zero h a j e,mul_zero,mul_zero]
  | true => simp [ProverResponseLaw.insert,marked,e]

theorem transported (h : Bits w) :
    run (prepare S) * difference S.dim k h = F[h] * (J - gate P h * J) := by
  rw [difference,Matrix.mul_sub,fixes,prepared,Matrix.mul_sub, start]

end
end OwfCommit.RowOperatorPrepare
