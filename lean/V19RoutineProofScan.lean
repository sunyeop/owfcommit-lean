import V19RoutineProofFrame

/-! Read unary fields and framed values. Traverse a computed number of frames with a decreasing suffix bound. -/
namespace OwfCommit.V19RoutineProofScan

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
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

theorem frame_split (v t : Word) : value (frame v ++ t) = v ∧ rest (frame v ++ t) = t := by
  have e := (parsed (frame v ++ t)).symm.trans (GraphWire.parseFrame_append v t)
  split at e <;> simp_all

@[simp] theorem left (v t : Word) : value (frame v ++ t) = v := (frame_split v t).1
@[simp] theorem right (v t : Word) : rest (frame v ++ t) = t := (frame_split v t).2

def skip (v : Word) (j : ℕ) := rest^[j] v

@[simp] theorem skip_zero (v : Word) : skip v 0 = v := rfl

theorem next (v : Word) (j : ℕ) : skip v (j+1) = rest (skip v j) :=
  Function.iterate_succ_apply' ..

theorem past (v t : Word) (j : ℕ) : skip (frame v ++ t) (j+1) = skip t j := by
  rw [skip,Function.iterate_succ_apply,right,skip]

theorem suffix (v : Word) (j : ℕ) : (skip v j).length ≤ v.length := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [next,V19RoutineProofFrame.rest,List.length_drop]
    omega

variable {X : Type} {r j : X → ℕ} {u v w : X → Word}

theorem wrap (input : Fits r u) (V : Computes r u v) :
    Computes r u (fun x => frame (v x)) :=
  V19RoutineProofPair.mk input (len input V) V

theorem prefixLen (input : Fits r u) (V : Computes r u v) :
    Computes r u (digits fun x => leading (v x)) := by
  choose t h using fun x => padded (v x)
  have data : Computes r u (pair (fun x => leading (v x)) t) :=
    (cat input V (literal input [false])).output h
  exact data.seq (V19RoutineProofPair.head (fits_of_computes data input))

theorem read (input : Fits r u) (V : Computes r u v) :
    Computes r u (fun x => value (v x)) ∧ Computes r u (fun x => rest (v x)) ∧
    Computes r u (fun x => [(parseFrame (v x)).isSome]) := by
  have L := prefixLen input V
  have one := number input 1
  have all := plus input (times input (number input 2) L) one
  have good := natLt input all (plus input (len input V) one)
  refine ⟨take input (drop input V (plus input L one)) L,drop input V all,good.output ?_⟩
  intro x
  simp only [parsed,Nat.lt_succ_iff]
  split <;> simp_all

theorem scan (input : Fits r u) (V : Computes r u v) (J : Computes r u (digits j)) :
    Computes r u (fun x => skip (v x) (j x)) := by
  apply V19RoutineProofLoop.iterate (state := fun x i => skip (v x) i) input V J
  let st := fun i : Range j => skip (v i.1) i.2.val
  have H : Fits (source j r) st :=
    ((fits_of_computes V input).restrict (fun i : Range j => i.1)).mono
      (fun i => suffix _ _)
  exact (read H (identity _ st)).2.1.output (fun _ => (next ..).symm)

theorem field (input : Fits r u) (V : Computes r u v) (J : Computes r u (digits j)) :
    Computes r u (fun x => value (skip (v x) (j x))) :=
  (read input (scan input V J)).1

theorem project (input : Fits r u) (C : Computes r u (fun x => frame (v x) ++ w x)) :
    Computes r u v ∧ Computes r u w := by
  have h := read input C
  exact ⟨h.1.output (fun _ => left ..),h.2.1.output (fun _ => right ..)⟩

end OwfCommit.V19RoutineProofScan
