import V19RoutineProofScan

/-! A list of message pairs stored as two framed fields per entry, with an outer count. -/
namespace OwfCommit.V19RoutineProofTrace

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

def item (e : Message × Message) : Word := frame e.1 ++ frame e.2

def body (t : Transcript) : Word := t.flatMap item

def record (t : Transcript) : Word := pack t.length (body t)

theorem body_nil : body [] = [] := rfl

theorem body_cons (e : Message × Message) (t : Transcript) :
    body (e::t) = frame e.1 ++ (frame e.2 ++ body t) := by
  simp [body,item]

theorem body_append (t s : Transcript) : body (t ++ s) = body t ++ body s := by
  simp [body]

theorem skip_drop (t : Transcript) (i : ℕ) : skip (body t) (2*i) = body (t.drop i) := by
  induction i generalizing t with
  | zero => rfl
  | succ i ih =>
    cases t with
    | nil =>
      rw [Nat.mul_succ,show 2*i+2 = 2*i+1+1 from rfl, V19RoutineProofScan.next,
        V19RoutineProofScan.next,ih,List.drop_nil,List.drop_nil]
      rfl
    | cons e t =>
      rw [body_cons,Nat.mul_succ,show 2*i+2 = 2*i+1+1 from rfl,past,past,ih,List.drop_succ_cons]

theorem first (t : Transcript) (i : Fin t.length) :
    value (skip (body t) (2*i.val)) = (t.get i).1 := by
  rw [skip_drop,List.drop_eq_getElem_cons i.isLt,body_cons,V19RoutineProofScan.left]
  rfl

theorem second (t : Transcript) (i : Fin t.length) :
    value (skip (body t) (2*i.val+1)) = (t.get i).2 := by
  rw [V19RoutineProofScan.next,skip_drop,List.drop_eq_getElem_cons i.isLt,body_cons,
    V19RoutineProofScan.right,V19RoutineProofScan.left]
  rfl

theorem prefix_part (t : Transcript) (i : ℕ) :
    (body t).take ((body t).length - (body (t.drop i)).length) = body (t.take i) := by
  have h : body t = body (t.take i) ++ body (t.drop i) := by rw [← body_append,List.take_append_drop]
  rw [h,List.length_append,Nat.add_sub_cancel,List.take_left]

theorem body_index (t : Transcript) :
    (List.finRange t.length).flatMap (fun i => item (t.get i)) = body t := by
  have e : (List.finRange t.length).map t.get = t := by
    rw [← List.ofFn_eq_map,List.ofFn_get]
  rw [← List.flatMap_map,e]
  rfl

theorem body_injective : Function.Injective body := by
  intro t
  induction t with
  | nil =>
    rintro (_|⟨a,b⟩) e
    · rfl
    · have := congrArg List.length e
      simp [body_nil,body_cons,GraphWire.frame_length] at this
      omega
  | cons a t ih =>
    rintro (_|⟨b,s⟩) e
    · have := congrArg List.length e
      simp [body_nil,body_cons,GraphWire.frame_length] at this
    · rw [body_cons,body_cons] at e
      have h := congrArg parseFrame e
      simp only [GraphWire.parseFrame_append,Option.some.injEq,Prod.mk.injEq] at h
      have k := congrArg parseFrame h.2
      simp only [GraphWire.parseFrame_append,Option.some.injEq,Prod.mk.injEq] at k
      exact congrArg₂ List.cons (Prod.ext h.1 k.1) (ih k.2)

end OwfCommit.V19RoutineProofTrace
