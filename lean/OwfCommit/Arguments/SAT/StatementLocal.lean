import OwfCommit.Arguments.SAT.StatementArcs
import OwfCommit.Arguments.SAT.Input
import OwfCommit.Arguments.GraphAccess.Basic

/-! Compute the row and clause tests from unary indices. Extending the input
with a loop counter leaves the original literal routine available. -/

namespace OwfCommit.Sat.Statement

open StackProgramCode
open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin (digits plus)
open WordAlgorithmJoin renaming number → constant
open WordAlgorithmMul (times)
open WordAlgorithmRelease (literal)
open WordAlgorithmPredicate (Checks natEq transfer)
open WordAlgorithmSum (numEq modulo)
open GateArithmeticTable (room lift source extended)
open scoped Classical

set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r v c a b : X → ℕ} {u : X → Word}
    {F : ∀ x, Formula (v x) (c x)}

theorem with_index {n : X → ℕ} (h : Input r u v c F) (N : Computes r u (digits n)) :
    Input (source n r) (extended n u) (fun t => v t.1) (fun t => c t.1) (fun t => F t.1) := by
  have D := room h.fits N
  refine ⟨D,lift h.fits N h.vars,lift h.fits N h.clauses,?_⟩
  intro Y p m w i j bit W R U I J B
  exact h.literal (fun y => (p y).1) i j bit W R
    (U.compose (f := p) (WordAlgorithmPair.tail D) R) I J B

theorem either {P Q : X → Prop} [DecidablePred P] [DecidablePred Q] (d : Fits r u)
    (A : Checks r u P) (B : Checks r u Q) : Checks r u (fun x => P x ∨ Q x) := by
  apply transfer (WordAlgorithmPredicate.not d (WordAlgorithmPredicate.and d
    (WordAlgorithmPredicate.not d A) (WordAlgorithmPredicate.not d B)))
  intro x
  simp only [← not_or, not_not]

private theorem pair {s t : X → ℕ} (d : Fits r u)
    (A : Computes r u (digits a)) (B : Computes r u (digits b))
    (S : Computes r u (digits s)) (T : Computes r u (digits t)) :
    Checks r u (fun x => s x = a x ∧ t x = b x) :=
  WordAlgorithmPredicate.and d (natEq d S A) (natEq d T B)

theorem stride_code (d : Fits r u) (C : Computes r u (digits c)) :
    Computes r u (digits fun x => stride (c x)) :=
  plus d (times d (constant d 3) C) (constant d 4)

theorem boundary_code (h : Input r u v c F)
    (A : Computes r u (digits a)) (B : Computes r u (digits b))
    (i : ∀ x, Fin (v x+1)) (I : Computes r u (digits fun x => (i x).val)) :
    Checks r u (fun x => Boundary (c x) (a x) (b x) (i x)) := by
  have d := h.fits
  have one := constant d 1
  have next : Computes r u (digits fun x => (i x + 1).val) := by
    apply numEq (modulo d (plus d I one) (plus d h.vars one))
    intro x
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  have W := stride_code d h.clauses
  have E := times d I W
  have N := times d next W
  have gap := times d (constant d 3) h.clauses
  have L := plus d E one
  have R := plus d E (plus d gap (constant d 3))
  have fst := plus d E (constant d 2)
  have last := plus d E (plus d gap (constant d 2))
  have start := either d (pair d A B E L) (pair d A B E R)
  have leave := either d (pair d A B L N) (pair d A B R N)
  have left := either d (pair d A B L fst) (pair d A B fst L)
  have right := either d (pair d A B R last) (pair d A B last R)
  exact transfer (either d (either d start leave) (either d left right)) (fun _ => Iff.rfl)

theorem interior_code (h : Input r u v c F)
    (A : Computes r u (digits a)) (B : Computes r u (digits b))
    (i : ∀ x, Fin (v x+1)) (j : ∀ x, Fin (c x))
    (I : Computes r u (digits fun x => (i x).val))
    (J : Computes r u (digits fun x => (j x).val)) :
    Checks r u (fun x => Interior (F x) (a x) (b x) (i x) (j x)) := by
  have d := h.fits
  have lit (bit : Bool) : Checks r u (fun x => F x (i x) (j x) bit = true) := by
    apply (h.literal (fun x => x) i j (fun _ => bit) d (self r)
      (identity r u) I J (literal d [bit])).output
    intro x
    simp
  have W := stride_code d h.clauses
  have E := times d I W
  have step := times d (constant d 3) J
  have next := times d (constant d 3) (plus d J (constant d 1))
  have L := plus d E (plus d step (constant d 2))
  have R := plus d E (plus d next (constant d 2))
  have U := plus d E (plus d step (constant d 3))
  have V := plus d E (plus d step (constant d 4))
  have K := plus d (times d (plus d h.vars (constant d 1)) W) J
  have left := either d (pair d A B L U) (pair d A B U L)
  have right := either d (pair d A B R V) (pair d A B V R)
  have path := either d (pair d A B U V) (pair d A B V U)
  have positive := WordAlgorithmPredicate.and d (lit true)
    (either d (pair d A B U K) (pair d A B K V))
  have negative := WordAlgorithmPredicate.and d (lit false)
    (either d (pair d A B V K) (pair d A B K U))
  exact transfer (either d (either d left right) (either d path (either d positive negative)))
    (fun _ => Iff.rfl)

end OwfCommit.Sat.Statement
