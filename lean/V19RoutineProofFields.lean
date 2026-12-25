import V19RoutineProofScan

/-! Canonical fixed-size arrays of length-framed words with exact re-encoding on successful parses. -/
namespace OwfCommit.V19RoutineProofFields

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
open V19RoutineProofFrame
open V19RoutineProofScan (skip past scan wrap field)
open GraphWire (encodeVector parseVector)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

theorem unframe {v a b : Word} (ok : parseFrame v = some (a,b)) :
    v = frame a ++ b := by
  rcases decompose v with e | ⟨t,e⟩
  · rw [e,parseFrame,read_all] at ok
    contradiction
  · generalize leading v = n at e
    rw [e,parseFrame,show readUnary (pack n t) = some (n,t) from GraphWire.readUnary_prefix ..] at ok
    change takeExact n t = some (a,b) at ok
    rw [exact_take] at ok
    split at ok
    · rename_i len
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
      rw [e,frame,List.length_take,Nat.min_eq_left len,pack,List.append_assoc,List.cons_append,List.take_append_drop]
    · contradiction

abbrev fields {n : ℕ} (v : Fin n → Word) := encodeVector frame v

theorem fields_eq {n : ℕ} (v : Fin n → Word) :
    fields v = (List.finRange n).flatMap (fun i => frame (v i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ,List.flatMap_cons,List.flatMap_map]
    exact congrArg (frame (v 0) ++ ·) (ih (Fin.tail v))

theorem after {n : ℕ} (v : Fin n → Word) (t : Word) : skip (fields v ++ t) n = t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change skip (frame (v 0) ++ fields (Fin.tail v) ++ t) (n+1) = t
    rw [List.append_assoc,past,ih]

theorem nth {n : ℕ} (v : Fin n → Word) (t : Word) (i : Fin n) :
    value (skip (fields v ++ t) i.val) = v i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    change value (skip (frame (v 0) ++ fields (Fin.tail v) ++ t) i.val) = _
    rw [List.append_assoc]
    cases i using Fin.cases with
    | zero => simp
    | succ i => rw [Fin.val_succ,past,ih]; rfl

theorem restore {n : ℕ} {v : Fin n → Word} {w t : Word}
    (ok : parseVector parseFrame n w = some (v,t)) : w = fields v ++ t := by
  induction n generalizing w with
  | zero =>
    exact (Prod.mk.inj (Option.some.inj ok)).2
  | succ n ih =>
    cases h : parseFrame w with
    | none => simp [parseVector,h] at ok
    | some p =>
      rcases p with ⟨x,y⟩
      cases g : parseVector parseFrame n y with
      | none => simp [parseVector,h,g] at ok
      | some z =>
        rcases z with ⟨v',t'⟩
        simp only [parseVector,h,g,Option.bind_eq_bind,Option.bind,Option.pure_def,
          Option.some.injEq,Prod.mk.injEq] at ok
        obtain ⟨rfl,rfl⟩ := ok
        rw [unframe h,ih g]
        simp [fields,encodeVector]

def guess (n : ℕ) (w : Word) : Fin n → Word := fun i => value (skip w i.val)

theorem parse_eq (n : ℕ) (w : Word) :
    parseVector parseFrame n w = if w = fields (guess n w) ++ skip w n then
      some (guess n w,skip w n) else none := by
  split
  · rename_i e
    exact (congrArg (parseVector parseFrame n) e).trans
      (GraphWire.parseVector_append frame parseFrame GraphWire.parseFrame_append _ _)
  · rename_i bad
    cases e : parseVector parseFrame n w with
    | none => rfl
    | some p =>
      obtain ⟨v,t⟩ := p
      have h := restore e
      exfalso
      apply bad
      have words : guess n w = v := funext fun i => by rw [guess,h,nth]
      rw [words,h,after]

end OwfCommit.V19RoutineProofFields
