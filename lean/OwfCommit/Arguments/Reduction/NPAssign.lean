import OwfCommit.Arguments.Reduction.NPAssignLayer

/-! Uniform circuit evaluation. Every update reads the unchanged statement
and the preceding layer. The loop state always stores one layer. -/
namespace OwfCommit.CircuitNP

open _root_.OwfCommit.Sat (Assignment)
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmJoin (digits size)
open WordAlgorithmLoop (Range)
open GateArithmeticTable (source)
open WordAlgorithmBit (readBit)
open WordAlgorithmSlice (joinWords joinBound join)

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {v : Message → ℕ} {C : ∀ x, Circuit (v x)}
    {X : Type} {r : X → ℕ} {u : X → Word} {x w : X → Message}

theorem uniform_run (h : Uniform v C) (input : Fits r u) (hx : Computes r u x)
    {a : ∀ y, Assignment (v (x y))} (ha : Computes r u (fun y => List.ofFn (a y))) :
    Computes r u (fun y => List.ofFn (run (C (x y)) (a y))) := by
  let n := fun y => v (x y)+1
  let state := fun y k => joinWords (x y) (List.ofFn (layer (C (x y)) (a y) k))
  have N : Computes r u (digits n) := AssignUniform.count h input hx
  have A : Computes r u (fun y => state y 0) := join input hx ha
  have B : WordAlgorithmLoop.Advances r n state := by
    let p := fun t : Range n => t.1
    let prev := fun t : Range n => layer (C (x (p t))) (a (p t)) t.2.val
    have S : Fits (source n r) (fun t => List.ofFn (prev t)) := by
      simp only [Fits,List.length_ofFn]
      exact (size input N).restrict p
    have J := joinBound (Poly.restrict (fits_of_computes hx input) p) S
    have P := WordAlgorithmSlice.split J
    exact join J P.1 (AssignUniform.update h (a := prev) J P.1 P.2)
  have L := WordAlgorithmLoop.iterate (state := state) input A N B
  have H := fits_of_computes L input
  exact L.seq (WordAlgorithmSlice.split (u := x)
    (v := fun y => List.ofFn (run (C (x y)) (a y))) H).2

theorem uniform_assign (h : Uniform v C)
    {X : Type} {r : X → ℕ} {u : X → Word} {x w : X → Message}
    (input : Fits r u) (hx : Computes r u x)
    (hw : Computes r u w) :
    Computes r u (fun y => List.ofFn (assign (C (x y)) (w y))) :=
  uniform_run h input hx (a := fun y => seed (v (x y)) (w y)) (AssignUniform.initial h input hx hw)

theorem uniform_values (h : Uniform v C)
    {X : Type} {r : X → ℕ} {u : X → Word} {x w : X → Message}
    (input : Fits r u) (hx : Computes r u x)
    (hw : Computes r u w) :
    Sat.Values r u (fun y => v (x y)) (fun y => assign (C (x y)) (w y)) := by
  intro Y p m z i fit scale original I
  have A := uniform_assign h input hx hw
  exact readBit (v := fun y => assign (C (x (p y))) (w (p y))) (i := i) fit
    (original.seq ((A.restrict p).raise scale)) I

end OwfCommit.CircuitNP
