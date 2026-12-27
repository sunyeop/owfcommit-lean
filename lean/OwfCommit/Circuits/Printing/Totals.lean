import OwfCommit.Circuits.Printing.Stream

/-!
# Total and remaining widths of a public list of rounds

The width routine receives its own round index followed by the public
word. For a suffix beginning at d, enumerate the shorter interval and
run the original routine at d+j. No assumption of equal widths or
positive round count is needed.
-/
namespace OwfCommit.PrintedCircuit

open WordAlgorithmCalc (Fits Computes)
open WordAlgorithmJoin (digits number plus)
open WordAlgorithmSub (minus)
open WordAlgorithmLoop (Range)
open WordAlgorithmPair (mk tail)
open WordAlgorithmTable (Given)
open WordAlgorithmSum (numEq)
open GateArithmeticTable (source extended room index lift)
open StackProgramUnary (ones)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

private def offset {n : ℕ} (d : ℕ) (j : Fin (n-d)) : Fin n :=
  ⟨d+j.val,by omega⟩

private theorem drop_fin (n d : ℕ) :
    (List.finRange n).drop d = (List.finRange (n-d)).map (offset (n := n) d) := by
  apply List.ext_getElem
  · simp
  · intro i h g
    simp only [List.getElem_map,List.getElem_drop,List.getElem_finRange,offset]
    rfl

variable {X : Type} {r n : X → ℕ} {u : X → Message}
    {q : ∀ x, Fin (n x) → ℕ}

theorem totals (F : Fits r u) (N : Computes r u (digits n))
    (Q : Given r u n (fun x i => ones (q x i))) :
    Computes r u (digits (fun x => ((List.finRange (n x)).map (q x)).sum)) := by
  apply numEq (WordAlgorithmSum.sum F N (f := q) Q)
  intro x
  rw [← List.ofFn_eq_map,List.sum_ofFn]

theorem tails (F : Fits r u) (N : Computes r u (digits n))
    (Q : Given r u n (fun x i => ones (q x i))) :
    Given r u n (fun x i => ones ((((List.finRange (n x)).drop (i.val+1)).map (q x)).sum)) := by
  let d (i : Range n) := i.2.val+1
  let len (i : Range n) := n i.1 - d i
  let atRound (j : Range len) : Range n :=
    ⟨j.1.1,offset (n := n j.1.1) (d j.1) j.2⟩
  have H := room F N
  have D : Computes (source n r) (extended n u) (digits d) :=
    plus H (index F N) (number H 1)
  have L : Computes (source n r) (extended n u) (digits len) :=
    minus H (lift F N N) D
  have G := room H L
  have original : Computes (source len (source n r)) (extended len (extended n u))
      (fun j => u j.1.1) :=
    (tail G).seq ((tail H).restrict (fun j : Range len => j.1))
  have request : Computes (source len (source n r)) (extended len (extended n u))
      (fun j => extended n u (atRound j)) :=
    mk G (plus G (lift H L D) (index H L)) original
  let widths (i : Range n) (j : Fin (len i)) := q i.1 (offset (n := n i.1) (d i) j)
  have each : Given (source n r) (extended n u) len (fun i j => ones (widths i j)) := by
    unfold Given at Q
    exact request.seq (Q.restrict atRound)
  unfold Given
  apply (totals H L (q := widths) each).output
  intro i
  simp only [digits,drop_fin,List.map_map,Function.comp_def,widths,len,d]

end OwfCommit.PrintedCircuit
