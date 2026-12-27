import OwfCommit.Arguments.SAT.Matrix

/-! Split adjacency into the eight row-end arcs and ten arcs at each clause.
There is no need to decode an arbitrary putative vertex number. -/

namespace OwfCommit.Sat.Statement

variable {v c : ℕ}

def AtPair (x y : ℕ) (a b : Vertex v c) : Prop := number a = x ∧ number b = y

def Boundary (c x y : ℕ) (i : Fin (v+1)) : Prop :=
  let hit : Vertex v c → Vertex v c → Prop := AtPair x y
  (((hit (.entry i) (.left i) ∨ hit (.entry i) (.right i)) ∨
    (hit (.left i) (.entry (i+1)) ∨ hit (.right i) (.entry (i+1)))) ∨
   ((hit (.left i) (.buf i 0) ∨ hit (.buf i 0) (.left i)) ∨
    (hit (.right i) (.buf i (Fin.last c)) ∨ hit (.buf i (Fin.last c)) (.right i))))

def Interior (F : Formula v c) (x y : ℕ) (i : Fin (v+1)) (j : Fin c) : Prop :=
  let hit : Vertex v c → Vertex v c → Prop := AtPair x y
  (((hit (.buf i j.castSucc) (.a i j) ∨ hit (.a i j) (.buf i j.castSucc)) ∨
    (hit (.buf i j.succ) (.b i j) ∨ hit (.b i j) (.buf i j.succ))) ∨
   ((hit (.a i j) (.b i j) ∨ hit (.b i j) (.a i j)) ∨
    ((F i j true = true ∧ (hit (.a i j) (.check j) ∨ hit (.check j) (.b i j))) ∨
     (F i j false = true ∧ (hit (.b i j) (.check j) ∨ hit (.check j) (.a i j))))))

private theorem found {F : Formula v c} {x y : ℕ} {a b : Vertex v c}
    (p : AtPair x y a b) (e : Arc F a b) : Adj F x y :=
  ⟨a,b,p.1,p.2,e⟩

theorem adj_iff (F : Formula v c) (x y : ℕ) :
    Adj F x y ↔ ∃ i, Boundary c x y i ∨ ∃ j, Interior F x y i j := by
  constructor
  · rintro ⟨a,b,rfl,rfl,e⟩
    cases e with
    | startL i | startR i | exitL i | exitR i | leftIn i | leftOut i | rightIn i | rightOut i =>
      exact ⟨i, Or.inl (by simp [Boundary, AtPair])⟩
    | beforeA i j | afterA i j | beforeB i j | afterB i j | direct i j | back i j =>
      exact ⟨i, Or.inr ⟨j, by simp [Interior, AtPair]⟩⟩
    | enterT i j h | leaveT i j h | enterF i j h | leaveF i j h =>
      exact ⟨i, Or.inr ⟨j, by simp [Interior, AtPair, h]⟩⟩
  · rintro ⟨i,p|⟨j,p⟩⟩
    · rcases p with (((e|e)|(e|e))|((e|e)|(e|e)))
      · exact found e (.startL i)
      · exact found e (.startR i)
      · exact found e (.exitL i)
      · exact found e (.exitR i)
      · exact found e (.leftIn i)
      · exact found e (.leftOut i)
      · exact found e (.rightIn i)
      · exact found e (.rightOut i)
    · rcases p with (((e|e)|(e|e))|((e|e)|(⟨h,e|e⟩|⟨h,e|e⟩)))
      · exact found e (.beforeA i j)
      · exact found e (.afterA i j)
      · exact found e (.beforeB i j)
      · exact found e (.afterB i j)
      · exact found e (.direct i j)
      · exact found e (.back i j)
      · exact found e (.enterT i j h)
      · exact found e (.leaveT i j h)
      · exact found e (.enterF i j h)
      · exact found e (.leaveF i j h)

end OwfCommit.Sat.Statement
