import V19SatWitnessLists

/-! A single finite routine emits the prescribed directed tour word on every
assignment, even when some clause is never visited. -/
namespace OwfCommit.V19Sat

open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofGrowth
open V19RoutineProofJoin (digits plus)
open V19RoutineProofMul (times)
open V19RoutineProofRelease (literal)
open V19RoutineProofLoop (Range)
open V19RoutineProofTable (table)
open V19CircuitProofTable (room source extended index)
open V19CircuitProofPacket (cat)
open V19RoutineProofPredicate (Checks transfer natLt iteWord)
open V19ResponderProofData (Access)
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {X Y : Type} {r v c : X → ℕ} {u : X → Word}
    {F : ∀ x, Formula (v x) (c x)} {s : ∀ x, Assignment (v x)}
    {m : Y → ℕ} {w : Y → Word} {p : Y → X}

namespace WitnessUniform

variable (h : Input r u v c F) (a : Values r u v s)
    (A : Access r u m w p)
    (i : ∀ y, Fin (v (p y)+1)) (I : Num m w (fun y => (i y).val))

theorem step {n : X → ℕ} (H : Fits r u) (N : Num r u n) :
    Num r u (fun x => stride (n x)) :=
  plus H (times H (constant H 3) N) (constant H 4)

include h a A I

theorem emitBlock (j : ∀ y, Fin (c (p y))) (J : Num m w (fun y => (j y).val)) :
    Both m w (fun y => block (F (p y)) (s (p y)) (i y) (j y)) := by
  have C := step A.fit (A.get h.clauses)
  have base := times A.fit I C
  have endRows := times A.fit (plus A.fit (A.get h.vars) (constant A.fit 1)) C
  have K := times A.fit (constant A.fit 3) J
  have K' := times A.fit (constant A.fit 3) (plus A.fit J (constant A.fit 1))
  have L := singleton A.fit (fun y => Vertex.a (i y) (j y))
    (plus A.fit base (plus A.fit K (constant A.fit 3)))
  have M := singleton A.fit (fun y => @Vertex.check (v (p y)) (c (p y)) (j y))
    (plus A.fit endRows J)
  have R := singleton A.fit (fun y => Vertex.b (i y) (j y))
    (plus A.fit base (plus A.fit K (constant A.fit 4)))
  have Z := singleton A.fit (fun y => Vertex.buf (i y) (j y).succ)
    (plus A.fit base (plus A.fit K' (constant A.fit 2)))
  have U := optional A.fit (selected h a A i j I J) M
  exact combine A.fit (combine A.fit L U) (combine A.fit R Z)

theorem emitChain :
    Both m w (fun y => chain (F (p y)) (s (p y)) (i y)) := by
  have C := A.get h.clauses
  have base := times A.fit I (step A.fit C)
  have L := singleton A.fit (fun y => @Vertex.left (v (p y)) (c (p y)) (i y))
    (plus A.fit base (constant A.fit 1))
  have Z := singleton A.fit (fun y => @Vertex.buf (v (p y)) (c (p y)) (i y) 0)
    (plus A.fit base (constant A.fit 2))
  have R := singleton A.fit (fun y => @Vertex.right (v (p y)) (c (p y)) (i y))
    (plus A.fit base (plus A.fit (times A.fit (constant A.fit 3) C) (constant A.fit 3)))
  have B := atIndex A.fit C
  have W := many A.fit C (fun y => block (F (p y)) (s (p y)) (i y))
    (emitBlock h a (A.trans B) (fun z => i z.1) (B.get I) (fun z => z.2) (index A.fit C))
  exact combine A.fit (combine A.fit (combine A.fit L Z) W) R

theorem emitRow :
    Computes m w (fun y => render false (row (F (p y)) (s (p y)) (i y))) := by
  have E := singleton A.fit (fun y => @Vertex.entry (v (p y)) (c (p y)) (i y))
    (times A.fit I (step A.fit (A.get h.clauses)))
  have T := emitChain h a A i I
  have V := a p i A.fit A.scale A.read I
  apply (cat A.fit (E false) (V19RoutineProofBit.byBit A.fit V (T false) (T true))).output
  intro y
  cases e : s (p y) (i y) <;> simp [row,e,render]

end WitnessUniform

theorem uniform_witness (h : Input r u v c F) (a : Values r u v s) :
    Computes r u (fun x => witness (F x) (s x)) := by
  have N := plus h.fits h.vars (WitnessUniform.constant h.fits 1)
  have A := WitnessUniform.atIndex h.fits N
  have W := WitnessUniform.emitRow h a A (fun z => z.2) (index h.fits N)
  apply (table h.fits N (f := fun x i => WitnessUniform.render false (row (F x) (s x) i)) W).output
  intro x
  simp [witness,tour,WitnessUniform.render,List.flatMap_assoc]

end
end OwfCommit.V19Sat
