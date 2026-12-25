import V19SatStatementLocal

/-! Compute the directed adjacency matrix by bounded loops over variables and
clauses. A zero clause count leaves every row-end test available. -/

namespace OwfCommit.V19Sat

open V19StackProofCode V19RoutineProofCalc
open V19RoutineProofJoin (digits plus)
open V19RoutineProofJoin renaming number → constant
open V19RoutineProofMul (times)
open V19RoutineProofSub (minus)
open V19RoutineProofRelease (literal)
open V19RoutineProofPredicate (Checks transfer)
open V19RoutineProofSum (modulo)
open V19CircuitProofTable (room lift index)
open V19CircuitProofPacket (cat)
open V19GuardProofBasic (existsFin)
open scoped Classical

set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r v c : X → ℕ} {u : X → Word} {F : ∀ x, Formula (v x) (c x)}

namespace Statement

theorem edge_code {a b : X → ℕ} (h : Input r u v c F)
    (A : Computes r u (digits a)) (B : Computes r u (digits b)) :
    Computes r u (fun x => [edge (F x) (a x) (b x)]) := by
  have d := h.fits
  have V := plus d h.vars (constant d 1)
  have row := with_index h V
  have I := index d V
  have L := lift d V A
  have R := lift d V B
  have ends := boundary_code row L R (fun i => i.2) I
  have C := row.clauses
  have f := row.fits
  have middle := interior_code (with_index row C) (lift f C L) (lift f C R)
    (fun j => j.1.2) (fun j => j.2) (lift f C I) (index f C)
  have clauses := existsFin
    (p := fun i j => Interior (F i.1) (a i.1) (b i.1) i.2 j) f C middle
  have rows := existsFin
    (p := fun x i => Boundary (c x) (a x) (b x) i ∨ ∃ j, Interior (F x) (a x) (b x) i j)
    d V (either f ends clauses)
  have result : Checks r u (fun x => Adj (F x) (a x) (b x)) :=
    transfer rows (fun x => (adj_iff (F x) (a x) (b x)).symm)
  exact result

theorem size_code (h : Input r u v c F) :
    Computes r u (digits fun x => lastIndex (v x) (c x)) := by
  have d := h.fits
  have rows := times d (plus d h.vars (constant d 1)) (stride_code d h.clauses)
  exact minus d (plus d rows h.clauses) (constant d 1)

end Statement

/-- A uniform CNF literal routine suffices to write the unary prefix and every
row-major adjacency bit of the directed Hamiltonian instance. -/
theorem uniform_statement (h : Input r u v c F) :
    Computes r u (fun x => statement (F x)) := by
  have d := h.fits
  have K := Statement.size_code h
  have N := plus d K (constant d 1)
  have M := times d N N
  have e := room d M
  have I := index d M
  have W := lift d M N
  have bit := Statement.edge_code (Statement.with_index h M)
    (V19RoutineProofSum.floor e I W) (modulo e I W)
  have matrix := V19RoutineProofTable.bits (g := fun x j =>
    let (i,k) := finProdFinEquiv.symm j
    graph (F x) i k) d M bit
  exact cat d K (cat d (literal d [false]) matrix)

end OwfCommit.V19Sat
