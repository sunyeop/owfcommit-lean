import V19RoutineProofHistory

/-! Framed stacks of arbitrary elements. Exact contribution of each item, including its share of the count header. -/
namespace OwfCommit.V19RoutineProofSequence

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
open V19RoutineProofFields
open V19RoutineProofTrace (record body item)
open V19RoutineProofHistory (History sizeOfTrace content make headPart tailPart singleton concat)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {α : Type}

def chunk (e : α → Word) (l : List α) := l.flatMap (fun a => frame (e a))
def serial (e : α → Word) (l : List α) := pack l.length (chunk e l)
def cost (e : α → Word) (a : α) := 2*(e a).length+2
def total (e : α → Word) (l : List α) := (l.map (cost e)).sum

theorem chunk_cons (e : α → Word) (a : α) (l : List α) :
    chunk e (a::l) = frame (e a) ++ chunk e l := rfl

theorem chunk_append (e : α → Word) (l t : List α) :
    chunk e (l ++ t) = chunk e l ++ chunk e t := by simp [chunk]

theorem total_cons (e : α → Word) (a : α) (l : List α) :
    total e (a::l) = cost e a + total e l := rfl

theorem total_append (e : α → Word) (l t : List α) :
    total e (l ++ t) = total e l + total e t := by simp [total]

theorem total_ofFn {n : ℕ} (e : α → Word) (a : Fin n → α) :
    total e (List.ofFn a) = ∑ i, cost e (a i) := by
  simp [total,List.map_ofFn,List.sum_ofFn,Function.comp_def]

theorem total_size (e : α → Word) (l : List α) :
    total e l = l.length + (chunk e l).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [total_cons,ih,List.length_cons,chunk_cons,List.length_append,GraphWire.frame_length,cost]
    omega

theorem serial_size (e : α → Word) (l : List α) :
    (serial e l).length = total e l+1 := by rw [serial,pack_len,total_size,Nat.add_assoc]

theorem skip_drop (e : α → Word) (l : List α) (j : ℕ) :
    skip (chunk e l) j = chunk e (l.drop j) := by
  induction j generalizing l with
  | zero => rfl
  | succ j ih =>
    cases l with
    | nil => rw [V19RoutineProofScan.next,ih,List.drop_nil,List.drop_nil]; rfl
    | cons a l => rw [chunk_cons,past,ih,List.drop_succ_cons]

theorem nth (e : α → Word) (l : List α) (i : Fin l.length) :
    value (skip (chunk e l) i.val) = e (l.get i) := by
  rw [skip_drop,List.drop_eq_getElem_cons i.isLt,chunk_cons,V19RoutineProofScan.left]
  rfl

theorem flat (e : α → Word) (l : List α) :
    (List.finRange l.length).flatMap (fun i => frame (e (l.get i))) = chunk e l := by
  have eq : (List.finRange l.length).map l.get = l := by
    rw [← List.ofFn_eq_map,List.ofFn_get]
  simpa only [chunk,List.flatMap_map] using congrArg (chunk e) eq

variable {X : Type} {r j : X → ℕ} {u : X → Word} {e : X → α → Word} {l : X → List α}

abbrev Data (r : X → ℕ) (u : X → Word) (e : X → α → Word) (l : X → List α) :=
  Computes r u (fun x => serial (e x) (l x))

theorem count (input : Fits r u) (L : Data r u e l) :
    Computes r u (digits fun x => (l x).length) :=
  L.seq (V19RoutineProofPair.head (a := fun x => (l x).length)
    (v := fun x => chunk (e x) (l x)) (fits_of_computes L input))

theorem data (input : Fits r u) (L : Data r u e l) :
    Computes r u (fun x => chunk (e x) (l x)) :=
  L.seq (V19RoutineProofPair.tail (a := fun x => (l x).length)
    (v := fun x => chunk (e x) (l x)) (fits_of_computes L input))

theorem get (input : Fits r u) (L : Data r u e l) {i : ∀ x, Fin (l x).length}
    (I : Computes r u (digits fun x => (i x).val)) :
    Computes r u (fun x => e x ((l x).get (i x))) :=
  (field input (data input L) I).output (fun _ => nth ..)

theorem tail (input : Fits r u) (L : Data r u e l) (J : Computes r u (digits j)) :
    Data r u e (fun x => (l x).drop (j x)) :=
  V19RoutineProofPair.mk input (numEq (minus input (count input L) J) (fun _ => List.length_drop.symm))
    ((scan input (data input L) J).output fun _ => skip_drop ..)

theorem push (input : Fits r u) (L : Data r u e l) {a : X → α}
    (A : Computes r u (fun x => e x (a x))) : Data r u e (fun x => a x :: l x) :=
  V19RoutineProofPair.mk input (plus input (count input L) (number input 1))
    (cat input (wrap input A) (data input L))

theorem build (input : Fits r u) (N : Computes r u (digits fun x => (l x).length))
    (H : Given r u (fun x => (l x).length) (fun x i => e x ((l x).get i))) : Data r u e l :=
  V19RoutineProofPair.mk input N ((table input N
    (f := fun x i => frame (e x ((l x).get i))) (wrap (room input N) H)).output (fun _ => flat ..))

end OwfCommit.V19RoutineProofSequence
