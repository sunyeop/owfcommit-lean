import OwfCommit.Arguments.Reduction.NPFormula
import OwfCommit.Protocol.HonestImplementation.Cases

/-! A literal query uses the quotient and remainder of the clause index by three.
Only the in-range branch requests a wire descriptor. The extra clause tests
the designated output wire. -/

namespace OwfCommit.CircuitNP

open StackProgramCode WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin (digits number plus)
open WordAlgorithmMul (times)
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmRelease (literal)
open WordAlgorithmBit (byBit)
open WordAlgorithmPredicate (natEq natLt)
open HonestImplementationBits (both neg)
open HonestImplementationCases (Bit byTest)

set_option backward.isDefEq.respectTransparency false

namespace Literal

variable {X : Type} {r : X → ℕ} {u : X → Word} {a b c : X → Bool}

private theorem choose (d : Fits r u) (A : Bit r u a) (B : Bit r u b) (C : Bit r u c) :
    Bit r u (fun t => if a t then b t else c t) :=
  (byBit d A B C).output (by intro t; dsimp only; split <;> rfl)

private theorem either (d : Fits r u) (A : Bit r u a) (B : Bit r u b) :
    Bit r u (fun t => a t || b t) :=
  (byBit d A (literal d [true]) B).output (by intro t; dsimp only; cases a t <;> rfl)

private theorem same (d : Fits r u) (A : Bit r u a) (B : Bit r u b) :
    Bit r u (fun t => a t == b t) :=
  (byBit d A B (neg d B)).output (by intro t; dsimp only; cases a t <;> cases b t <;> rfl)

private theorem hit {n : X → ℕ} (d : Fits r u) (i j : ∀ t, Fin (n t))
    (I : Computes r u (digits fun t => (i t).val))
    (J : Computes r u (digits fun t => (j t).val)) :
    Bit r u (fun t => i t == j t) := by
  apply (natEq d I J).output
  intro t
  exact congrArg (fun z => [z]) (Bool.eq_iff_iff.mpr (by simp [Fin.ext_iff]))

variable {v : Message → ℕ} {C : ∀ x, Circuit (v x)} {x : X → Message}

theorem size_code (h : Uniform v C) (d : Fits r u) (hx : Computes r u x) :
    Computes r u (digits fun t => v (x t)) :=
  hx.seq ((h.size.restrict x).raise (fits_of_computes hx d))

theorem local_code (h : Uniform v C) (d : Fits r u) (hx : Computes r u x)
    (i z : ∀ t, Fin (v (x t)+1)) {k : X → ℕ}
    (I : Computes r u (digits fun t => (i t).val)) (K : Computes r u (digits k))
    (Z : Computes r u (digits fun t => (z t).val)) (B : Bit r u b) :
    Bit r u (fun t => localClause (C (x t)) (i t) (k t) (z t) (b t)) := by
  have W := hx.seq ((h.width.restrict x).raise (fits_of_computes hx d))
  obtain ⟨gate,value,L,R⟩ := h.access x i d hx I
  have wire := hit d z i Z I
  have left := hit d z (fun t => (C (x t)).left (i t)) Z L
  have right := hit d z (fun t => (C (x t)).right (i t)) Z R
  have zero := both d (neg d B) (either d (either d wire left) right)
  have one := both d B (either d wire left)
  have two := both d B (either d wire right)
  have nand := choose d (natEq d K (number d 0)) zero
    (choose d (natEq d K (number d 1)) one two)
  have fixed := both d wire (same d B value)
  apply (choose d (natLt d I W) wire (choose d gate nand fixed)).output
  intro t
  simp only [localClause, decide_eq_true_eq, Bool.or_assoc]

theorem query (h : Uniform v C) (d : Fits r u) (hx : Computes r u x)
    (z : ∀ t, Fin (v (x t)+1)) (j : ∀ t, Fin (clauses (v (x t))))
    (Z : Computes r u (digits fun t => (z t).val))
    (J : Computes r u (digits fun t => (j t).val)) (B : Bit r u b) :
    Bit r u (fun t => formula (C (x t)) (z t) (j t) (b t)) := by
  have V := size_code h d hx
  have I := WordAlgorithmSum.floor d J (number d 3)
  have K := WordAlgorithmSum.modulo d J (number d 3)
  apply byTest d (natLt d I (plus d V (number d 1)))
  · intro Y p lt
    let i := fun y => (⟨(j (p y)).val / 3, of_decide_eq_true (lt y)⟩ : Fin (v (x (p y))+1))
    apply (local_code h (Poly.restrict d p) (hx.restrict p) i (fun y => z (p y))
      (I.restrict p) (K.restrict p) (Z.restrict p) (B.restrict p)).output
    intro y
    simp only [formula, i, dite_eq_left (of_decide_eq_true (lt y))]
  · intro Y p ge
    have last := hit d z (fun t => Fin.last (v (x t))) Z V
    apply ((both d last B).restrict p).output
    intro y
    simp only [formula, dite_eq_right (of_decide_eq_false (ge y))]

end Literal

/-- Uniform wire access supplies the literal routine at every input and every
polynomially bounded reindexing used by the graph and witness encoders. -/
theorem uniform_formula {v : Message → ℕ} {C : ∀ x, Circuit (v x)} (h : Uniform v C)
    {X : Type} {r : X → ℕ} {u : X → Word} {x : X → Message}
    (input : Fits r u) (hx : Computes r u x) :
    Sat.Input r u (fun y => v (x y)) (fun y => clauses (v (x y)))
      (fun y => formula (C (x y))) := by
  have V := Literal.size_code h input hx
  have one := number input 1
  have count := plus input (times input (number input 3) (plus input V one)) one
  refine ⟨input,V,count,?_⟩
  intro Y p m w i j b d bound old I J B
  exact Literal.query h d (old.compose (f := p) hx bound) i j I J B

end OwfCommit.CircuitNP
