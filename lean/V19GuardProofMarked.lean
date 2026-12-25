import V19GuardProofBasic

/-! Total scans of the variable-length marked witnesses, including truncated words. -/
namespace OwfCommit.V19GuardProofMarked

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofTable (room lift source extended)
open V19RoutineProofSum (numEq)
open V19CircuitProofPacket (cat)
open V19RoutineProofPredicate (Checks natEq natLt iteWord transfer)
open V19RoutineProofScan (skip scan wrap field prefixLen)
open V19RoutineProofTrace (record)
open V19RoutineProofSequence (Data)
open V19HonestProofCases (Bit byTest)
open V19HonestProofBits (both len neg)
open V19QueryProofBinary (count)
open V19QueryProofEdge (endpoints Permutation)
open HamiltonianProtocol MatrixGuess
open V19PublicKey V19IndexedWireHash
open V19FairTapeMachine (WidthCode)
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false

open V19GuardProofBasic
open V19RoutineProofFrame (rest value)
open private OwfCommit.GraphWire.cycleEntries OwfCommit.GraphWire.encodeMarked
  OwfCommit.GraphWire.cycleEntries_injective OwfCommit.GraphWire.edgeVector from GraphWire

def marked (w : Word) : Bool := decide (w.take 1 = [true])
def advance (w : Word) : Word := if marked w then rest w.tail else w.tail
def atSlot (w : Word) (i : ℕ) := advance^[i] w
def mark (w : Word) (i : ℕ) := marked (atSlot w.tail i)
def witness (w : Word) (i : ℕ) := value (atSlot w.tail i).tail

def candidate (h : ℕ) (w : Word) : CycleResponse h where
  cycle := Finset.univ.filter (fun e => mark w (pos e).val)
  witness e := witness w (pos e.val).val

theorem mark_mem {h : ℕ} (w : Word) (e : Edge h) :
    e ∈ (candidate h w).cycle ↔ mark w (pos e).val = true := by simp [candidate]

def entry (w : Word) : Option Word := if marked w then some (value w.tail) else none

theorem recover {m : ℕ} (v : Fin m → Option Word) (i : Fin m) :
    entry (atSlot (GraphWire.encodeVector OwfCommit.GraphWire.encodeMarked v) i.val) = v i := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [GraphWire.encodeVector]
    refine Fin.cases ?_ (fun j => ?_) i
    · change entry (OwfCommit.GraphWire.encodeMarked (v 0) ++ _) = v 0
      cases z : v 0 <;> simp [entry,marked,OwfCommit.GraphWire.encodeMarked]
    · rw [Fin.val_succ,atSlot,Function.iterate_succ_apply]
      have e (z : Option Word) (s : Word) : advance (OwfCommit.GraphWire.encodeMarked z ++ s) = s := by
        cases z <;> simp [advance,marked,OwfCommit.GraphWire.encodeMarked]
      rw [e]
      exact ih (Fin.tail v) j

theorem candidate_encoded {h : ℕ} (a : CycleResponse h) :
    candidate h (GraphWire.encode (.cycle a)) = a := by
  apply OwfCommit.GraphWire.cycleEntries_injective
  funext e
  let w := GraphWire.encode (.cycle a)
  have obs := recover (OwfCommit.GraphWire.edgeVector (OwfCommit.GraphWire.cycleEntries a)) (pos e)
  rw [OwfCommit.GraphWire.edgeVector,edge_pos] at obs
  refine Eq.trans ?_ obs
  change OwfCommit.GraphWire.cycleEntries (candidate h w) e = entry (atSlot w.tail (pos e).val)
  unfold OwfCommit.GraphWire.cycleEntries
  by_cases test : e ∈ (candidate h w).cycle
  · have g := (mark_mem w e).mp test
    unfold mark at g
    rw [dite_eq_left test,entry,ite_eq_left g]
    rfl
  · have g := mt (mark_mem w e).mpr test
    unfold mark at g
    rw [dite_eq_right test,entry,ite_eq_right g]

theorem encoded_slot {h : ℕ} (w : Word) (i : Fin (entries h)) :
    OwfCommit.GraphWire.encodeMarked
      (OwfCommit.GraphWire.edgeVector (OwfCommit.GraphWire.cycleEntries (candidate h w)) i) =
      if mark w i.val then true :: GraphWire.frame (witness w i.val) else [false] := by
  let e := (edgeOrder h).get i
  have present : e ∈ (candidate h w).cycle ↔ mark w i.val = true := by
    rw [mark_mem]; simp only [e,pos_edge]
  unfold OwfCommit.GraphWire.edgeVector OwfCommit.GraphWire.cycleEntries
  by_cases yes : mark w i.val = true
  · rw [dite_eq_left (present.mpr yes),ite_eq_left yes]
    simp only [OwfCommit.GraphWire.encodeMarked,candidate,pos_edge]
  · rw [dite_eq_right (mt present.mp yes),ite_eq_right yes]; rfl

theorem atSlot_length (w : Word) (j : ℕ) : (atSlot w j).length ≤ w.length := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [show atSlot w (j+1) = advance (atSlot w j) from Function.iterate_succ_apply' ..,advance]
    split <;> simp only [V19RoutineProofFrame.rest,List.length_drop,List.length_tail] <;> omega

variable {X : Type} {r j : X → ℕ} {u w : X → Word}

theorem test (input : Fits r u) (M : Computes r u w) : Bit r u (fun x => marked (w x)) :=
  V19RoutineProofEqual.words input (take input M (number input 1)) (literal input [true])

theorem scanAt (input : Fits r u) (M : Computes r u w) (J : Computes r u (digits j)) :
    Computes r u (fun x => atSlot (w x) (j x)) := by
  apply V19RoutineProofLoop.iterate (state := fun x i => atSlot (w x) i) input M J
  let st := fun i : Range j => atSlot (w i.1) i.2.val
  have H : Fits (source j r) st :=
    ((fits_of_computes M input).restrict (fun i : Range j => i.1)).mono (fun i => atSlot_length _ _)
  have R := V19RoutineProofSlice.discard (source j r) st
  have C := byBit H (test H (identity _ st)) (V19RoutineProofScan.read H R).2.1 R
  exact C.output (fun i => (Function.iterate_succ_apply' advance i.2.val (w i.1)).symm)

theorem readSlot (input : Fits r u) (M : Computes r u w) (J : Computes r u (digits j)) :
    Bit r u (fun x => mark (w x) (j x)) ∧ Computes r u (fun x => witness (w x) (j x)) := by
  have V := scanAt input (M.seq (V19RoutineProofSlice.discard ..)) J
  exact ⟨test input V,(V19RoutineProofScan.read input (V.seq (V19RoutineProofSlice.discard ..))).1⟩

end OwfCommit.V19GuardProofMarked
