import OwfCommit.Arguments.Graph.DirectedHamiltonian

/-! Dense CNF and the two directions of a row in the directed graph. -/
namespace OwfCommit.Sat
open DirectedHamiltonian HamiltonianProtocol
noncomputable section

abbrev Formula (v c : ℕ) := Fin (v+1) → Fin c → Bool → Bool
abbrev Assignment (v : ℕ) := Fin (v+1) → Bool

variable {v c : ℕ}

def Satisfies (F : Formula v c) (s : Assignment v) : Prop :=
  ∀ j : Fin c, ∃ i : Fin (v+1), F i j (s i) = true

def Pick (F : Formula v c) (s : Assignment v) (i : Fin (v+1)) (j : Fin c) : Prop :=
  F i j (s i) = true ∧ ∀ t : Fin (v+1), t.val < i.val → F t j (s t) = false

inductive Vertex (v c : ℕ) where
  | entry (i : Fin (v+1))
  | left (i : Fin (v+1))
  | right (i : Fin (v+1))
  | buf (i : Fin (v+1)) (j : Fin (c+1))
  | a (i : Fin (v+1)) (j : Fin c)
  | b (i : Fin (v+1)) (j : Fin c)
  | check (j : Fin c)
  deriving DecidableEq

inductive Arc (F : Formula v c) : Vertex v c → Vertex v c → Prop where
  | startL (i) : Arc F (.entry i) (.left i)
  | startR (i) : Arc F (.entry i) (.right i)
  | exitL (i) : Arc F (.left i) (.entry (i+1))
  | exitR (i) : Arc F (.right i) (.entry (i+1))
  | leftIn (i) : Arc F (.left i) (.buf i 0)
  | leftOut (i) : Arc F (.buf i 0) (.left i)
  | rightIn (i) : Arc F (.right i) (.buf i (Fin.last c))
  | rightOut (i) : Arc F (.buf i (Fin.last c)) (.right i)
  | beforeA (i) (j : Fin c) : Arc F (.buf i j.castSucc) (.a i j)
  | afterA (i) (j : Fin c) : Arc F (.a i j) (.buf i j.castSucc)
  | beforeB (i) (j : Fin c) : Arc F (.buf i j.succ) (.b i j)
  | afterB (i) (j : Fin c) : Arc F (.b i j) (.buf i j.succ)
  | direct (i j) : Arc F (.a i j) (.b i j)
  | back (i j) : Arc F (.b i j) (.a i j)
  | enterT (i j) (h : F i j true = true) : Arc F (.a i j) (.check j)
  | leaveT (i j) (h : F i j true = true) : Arc F (.check j) (.b i j)
  | enterF (i j) (h : F i j false = true) : Arc F (.b i j) (.check j)
  | leaveF (i j) (h : F i j false = true) : Arc F (.check j) (.a i j)

def stride (c : ℕ) := 3*c + 4
def count (v c : ℕ) := (v+1)*stride c + c
def lastIndex (v c : ℕ) := count v c - 1

theorem length_eq (v c : ℕ) : lastIndex v c + 1 = count v c := by
  unfold lastIndex count stride
  rw [Nat.succ_mul]
  omega

def number : Vertex v c → ℕ
  | .entry i => i.val * stride c
  | .left i => i.val * stride c + 1
  | .right i => i.val * stride c + (3*c+3)
  | .buf i j => i.val * stride c + (3*j.val+2)
  | .a i j => i.val * stride c + (3*j.val+3)
  | .b i j => i.val * stride c + (3*j.val+4)
  | .check j => (v+1)*stride c + j.val

open scoped Classical in
def block (F : Formula v c) (s : Assignment v) (i : Fin (v+1)) (j : Fin c) :
    List (Vertex v c) :=
  [.a i j] ++ (if Pick F s i j then [.check j] else []) ++ [.b i j, .buf i j.succ]

def chain (F : Formula v c) (s : Assignment v) (i : Fin (v+1)) : List (Vertex v c) :=
  [.left i,.buf i 0] ++ (List.finRange c).flatMap (block F s i) ++ [.right i]

def row (F : Formula v c) (s : Assignment v) (i : Fin (v+1)) : List (Vertex v c) :=
  .entry i :: (if s i then chain F s i else (chain F s i).reverse)

def tour (F : Formula v c) (s : Assignment v) : List (Vertex v c) :=
  (List.finRange (v+1)).flatMap (row F s)

def unary (t : ℕ) : Message := List.replicate t true ++ [false]

def witness (F : Formula v c) (s : Assignment v) : Message :=
  (tour F s).flatMap (fun z => unary (number z))

/-- The directed cycle induces a permutation without two-cycles. -/
structure Walk (F : Formula v c) where
  step : Equiv.Perm (Vertex v c)
  edge : ∀ x, Arc F x (step x)
  distinct : ∀ x, step (step x) ≠ x

end
end OwfCommit.Sat
