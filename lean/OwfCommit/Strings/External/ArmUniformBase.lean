import OwfCommit.Strings.External.Arm
import OwfCommit.Strings.Mark

/-!
# Reading a padded coordinate and verifying a requested prefix

The output program of the resized sender is indexed by all positions
below the bound. Its restriction to a shorter length has exactly the
same bit and witness on each remaining position. Only the length used
by this request must be computable from its input.
-/
namespace OwfCommit.LengthArm

open StringCommitment (Row Sender Uniform Request Public slot outputs valid)
open LengthBridge (resize Response)
open StackProgramCode (Word)
open TerminalCircuitArm (Coord desc desc_length)
open CHVStartupWirePadding (pairBasis pairBasis_apply)
open WordAlgorithmCalc (Computes Fits)
open WordAlgorithmJoin (digits)
open WordAlgorithmMul (times)
open WordAlgorithmSlice (take)
open WordAlgorithmHistory (History headPart tailPart)
open WordAlgorithmLoop (Range)
open GateArithmeticTable (room index extended)
open scoped Classical
open private OwfCommit.StringCommitment.subrequest from OwfCommit.Strings.Mark

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 2700

variable {X : Type} {r n p k : X → ℕ} {u : X → Word}

/-- The first coordinate is obtained by reading the original width,
even when the extra wires are not blank. -/
theorem take_base (p k : ℕ) (z : Coord (p+k)) :
    (desc z).take p = desc (base p k z) := by
  obtain ⟨⟨i,j⟩,rfl⟩ := (pairBasis p k).surjective z
  rw [base,Equiv.symm_apply_apply]
  have e : desc (pairBasis p k (i,j)) = desc i ++ desc j := by
    simp only [desc,pairBasis_apply,Equiv.symm_apply_apply,List.ofFn_fin_append]
  rw [e]
  simpa only [desc_length] using List.take_left (l₁ := desc i) (l₂ := desc j)

theorem base_code (z : ∀ j, Coord (p j+k j)) (F : Fits r u)
    (P : Computes r u (digits p)) (Z : Computes r u (fun j => desc (z j))) :
    Computes r u (fun j => desc (base (p j) (k j) (z j))) :=
  (take F Z P).output fun _ => take_base _ _ _

variable {m U : ℕ → ℕ} {A : Sender m} {R : Response A} {P : BitProtocol}

/-- The count for the conjunction is the actual requested length.
We only use the inequality with the upper bound to type each query. -/
theorem valid_code (ok : Public P) (b : Uniform (resize A R U))
    (x : X → Row) (h : X → ℕ) (le : ∀ j, h j ≤ U (n j))
    (z : ∀ j, Coord (A.width (n j)))
    (Q : Request r u n (fun j => (x j).1) (fun j => (x j).2))
    (L : Computes r u (digits h)) (Z : Computes r u (fun j => desc (z j))) :
    Computes r u (fun j => [valid P (resize A R (fun _ => h j)) (n j) (x j) (z j)]) := by
  let s : Range h → X := Sigma.fst
  have H := room Q.fit L
  have D : Computes (r ∘ s) (extended h u) (u ∘ s) := WordAlgorithmPair.tail H
  have T := OwfCommit.StringCommitment.subrequest Q s H D
  have J := index Q.fit L
  have N := ok.rounds.get T.fit T.security
  have S : History (r ∘ s) (extended h u)
      (fun y => slot P (n (s y)) y.2.val (x (s y)).1) :=
    headPart H (tailPart H T.trace (times H J N)) N
  let pos : ∀ y : Range h, Fin (U (n (s y))) :=
    fun y => ⟨y.2.val,lt_of_lt_of_le y.2.isLt (le (s y))⟩
  have O := b.opening (fun y => z (s y)) pos T (D.seq (Z.restrict s)) J
  let flag := fun j (i : Fin (h j)) =>
    let B := resize A R (fun _ => h j)
    P.verify (n j) (slot P (n j) i.val (x j).1)
      (outputs B (n j) (x j) (z j) i).1 (outputs B (n j) (x j) (z j) i).2
  apply (WordAlgorithmGather.every (b := flag) Q.fit L
    (ok.verify H T.security S O.1 O.2)).output
  intro j
  apply congrArg (fun v => [v])
  apply Bool.eq_iff_iff.mpr
  simp [List.all_eq_true,flag,valid,StringOpening.verify]

end
end OwfCommit.LengthArm
