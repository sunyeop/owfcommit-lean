import V19RoutineProofWidth
import V19RoutineProofBit

/-! Agreement between unary row offsets and the native packed bit order. -/
namespace OwfCommit.V19HashProofRows

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19PublicKey V19IndexedWireHash
open V19FairTapeMachine (WidthCode WidthProgram)
open V19GateStream (unary)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

theorem concat {m d : ℕ} (f : Fin m → Bits d) :
    (List.finRange m).flatMap (fun i => List.ofFn (f i)) = List.ofFn (NativeTargetHash.pack f) := by
  rw [List.ofFn_mul,List.flatMap_def,← List.ofFn_eq_map]
  congr 2
  funext i
  apply congrArg List.ofFn
  funext j
  have idx : (⟨i.val*d+j.val,by
      have h := Nat.mul_le_mul_right d i.isLt
      rw [Nat.succ_mul] at h
      omega⟩ : Fin (m*d)) = finProdFinEquiv (i,j) := by
    apply Fin.ext
    change i.val*d+j.val = j.val + d*i.val
    ring
  simp only [NativeTargetHash.pack,Equiv.coe_fn_mk,idx,Equiv.symm_apply_apply]

theorem row {m d : ℕ} (v : Bits (m*d)) (i : Fin m) :
    ((List.ofFn v).drop (i.val*d)).take d =
      List.ofFn (NativeTargetHash.pack.symm v i) := by
  have h := Nat.mul_le_mul_right d i.isLt
  rw [Nat.succ_mul] at h
  apply List.ext_getElem
  · simp only [List.length_take,List.length_drop,List.length_ofFn]
    omega
  · intro j hj h'
    simp only [List.getElem_take,List.getElem_drop,List.getElem_ofFn]
    apply congrArg v
    apply Fin.ext
    change i.val*d+j = j + d*i.val
    ring

variable {X : Type} {r a b : X → ℕ} {u : X → Word}

theorem nth {v : ∀ x, Bits (a x*b x)} {i : ∀ x, Fin (a x)} (input : Fits r u)
    (V : Computes r u (fun x => List.ofFn (v x))) (I : Computes r u (digits fun x => (i x).val))
    (B : Computes r u (digits b)) :
    Computes r u (fun x => List.ofFn (NativeTargetHash.pack.symm (v x) (i x))) :=
  (take input (V19RoutineProofSlice.drop input V (times input I B)) B).output (fun _ => row ..)

theorem flatten {v : ∀ x, Fin (a x) → Bits (b x)} (input : Fits r u)
    (A : Computes r u (digits a)) (rows : Given r u a (fun x i => List.ofFn (v x i))) :
    Computes r u (fun x => List.ofFn (NativeTargetHash.pack (v x))) :=
  (table input A rows).output (fun _ => concat _)

end OwfCommit.V19HashProofRows
