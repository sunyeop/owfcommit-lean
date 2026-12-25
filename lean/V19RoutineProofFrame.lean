import V19RoutineProofEqual

/-! Exact frame parser on every bit string. A missing delimiter and a short body are rejected. -/
namespace OwfCommit.V19RoutineProofFrame

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19FairTapeMachine (WidthCode WidthProgram)
open V19CircuitProofTable (room lift index source extended)
open V19RoutineProofSum (logTwo numEq testLt modulo)
open V19CircuitProofPacket (cat)
open TwoPhaseCommitment InteractiveHashing HonestOpening
open V19HonestProofBits
open V19RoutineProofVector (eqWord)
open V19RoutineProofPredicate
open V19HashProofValid (sized of_sized)
open GraphWire (readUnary takeExact parseFrame frame)
open V19RoutineProofEqual (words)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def leading : Word → ℕ
  | [] => 0
  | false::_ => 0
  | true::xs => leading xs + 1

theorem decompose (v : Word) : v = ones (leading v) ∨
    ∃ rest, v = pack (leading v) rest := by
  induction v with
  | nil => exact Or.inl rfl
  | cons b v ih =>
    cases b
    · exact Or.inr ⟨v,rfl⟩
    · rcases ih with e | ⟨rest,e⟩
      · left
        rw [leading,cons_ones]
        exact congrArg (true :: ·) e
      · right
        refine ⟨rest,?_⟩
        rw [leading,pack,cons_ones,List.cons_append]
        exact congrArg (true :: ·) e

theorem padded (v : Word) : ∃ rest, v ++ [false] = pack (leading v) rest := by
  rcases decompose v with e|⟨t,e⟩
  · exact ⟨[],congrArg (· ++ [false]) e⟩
  · refine ⟨t ++ [false],?_⟩
    exact (congrArg (· ++ [false]) e).trans (by simp [pack])

@[simp] theorem leading_pack (n : ℕ) (v : Word) : leading (pack n v) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pack,cons_ones,List.cons_append,leading]
    exact congrArg Nat.succ ih

theorem read_all (n : ℕ) : readUnary (ones n) = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cons_ones,readUnary,ih]; rfl

theorem exact_take (n : ℕ) (v : Word) :
    takeExact n v = if n ≤ v.length then some (v.take n,v.drop n) else none := by
  induction n generalizing v with
  | zero => simp [takeExact]
  | succ n ih =>
    cases v with
    | nil => simp [takeExact]
    | cons b v => by_cases h : n ≤ v.length <;> simp [takeExact,ih,h]

def enough (v : Word) := 2*leading v+1 ≤ v.length

def value (v : Word) := (v.drop (leading v+1)).take (leading v)

def rest (v : Word) := v.drop (2*leading v+1)

theorem parsed (v : Word) :
    parseFrame v = if 2*leading v+1 ≤ v.length then some (value v,rest v) else none := by
  rcases decompose v with e|⟨t,e⟩
  · have no : ¬ 2*leading v+1 ≤ v.length := by
      have len : v.length = leading v := by simpa [ones] using congrArg List.length e
      omega
    rw [ite_eq_right no,e,parseFrame,read_all]
    rfl
  · have general (n : ℕ) :
        parseFrame (pack n t) =
          if 2*leading (pack n t)+1 ≤ (pack n t).length then some (value (pack n t),rest (pack n t))
          else none := by
      have drop : (pack n t).drop (n+1) = t := by
        have len : (ones n ++ [false]).length = n+1 := by simp [ones]
        have e := List.drop_left (l₁ := ones n ++ [false]) (l₂ := t)
        simpa only [len,List.append_assoc,List.singleton_append,pack] using e
      have skip : (pack n t).drop (2*n+1) = t.drop n := by
        rw [show 2*n+1 = n+1+n by omega,← List.drop_drop,drop]
      have read : readUnary (pack n t) = some (n,t) := GraphWire.readUnary_prefix n t
      rw [parseFrame,read]
      change takeExact n t = _
      simp only [exact_take,value,rest,leading_pack,drop,skip,pack_len]
      split_ifs <;> first | rfl | omega
    exact e.symm ▸ general (leading v)

end OwfCommit.V19RoutineProofFrame
