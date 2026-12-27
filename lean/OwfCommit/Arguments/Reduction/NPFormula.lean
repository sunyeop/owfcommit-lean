import OwfCommit.Arguments.Reduction.NPVerifier

/-! NAND consistency uses three clauses per wire. A constant gets three
identical unit clauses and a free input gets three tautologies. -/
namespace OwfCommit.CircuitNP

open _root_.OwfCommit.Sat
variable {v : ℕ}

def clauses (v : ℕ) := 3 * (v+1) + 1

def localClause (C : Circuit v) (i : Fin (v+1)) (k : ℕ) (z : Fin (v+1)) (b : Bool) : Bool :=
  if i.val < C.width then z == i
  else if C.nand i then
    if k = 0 then !b && (z == i || z == C.left i || z == C.right i)
    else if k = 1 then b && (z == i || z == C.left i)
    else b && (z == i || z == C.right i)
  else (z == i) && (b == C.constant i)

def formula (C : Circuit v) : Formula v (clauses v) :=
  fun z j b =>
    if h : j.val / 3 < v+1 then
      localClause C ⟨j.val / 3,h⟩ (j.val % 3) z b
    else (z == Fin.last v) && b

end OwfCommit.CircuitNP
