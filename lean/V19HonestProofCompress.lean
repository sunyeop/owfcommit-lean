import V19HonestProofProcess

/-! Recover the record of a completed node solely from the wire, secret seed and current input. Incomplete wires never supply a record. -/
namespace OwfCommit.V19HonestProofCompress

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
open V19RoutineProofArray (front)
open V19RoutineProofGather (same every histories)
open V19HonestProofPrefix (entryAt)
open V19HonestProofExecute (Engine provided adapt)
open V19HonestProofPrimitives (Ops)
open V19HonestProofCases (Bit Some byTest defaultCase flag yes no)
open V19HonestProofPeek (single)
open V19HonestProofRow (row_unique tail_row)
open NativeHonestTree (Progress process NodeSpec exchanges)
open V19HonestProofSpec (Spec)
open V19HonestProofRules (challenges)
open V19HonestProofProgress (examine report finish advance)
open V19HonestProofNode (Node makeNode)
open V19HonestProofPeek (get)
open V19RoutineProofGather (gather)
open V19RoutineProofSequence (Data chunk serial total cost)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def compress (m : ℕ) (t : Transcript) : Transcript :=
  List.ofFn fun i : Fin m => ((get t (2*i.val+1)).1,(get t (2*i.val)).2)

theorem compress_cons (m : ℕ) (v w : Message × Message) (t : Transcript) :
    compress (m+1) (v::w::t) = (w.1,v.2)::compress m t := by
  rw [compress,List.ofFn_succ,compress]
  congr 2

theorem compress_eq {m k : ℕ} (p : ℕ) (a : PublicTranscript m k) :
    compress m (exchanges p a) = encodeFrom p a := by
  induction m generalizing p with
  | zero => simp [compress,encodeFrom,exchanges]
  | succ m ih =>
    change (Bits (k+m) × Bool) × PublicTranscript m k at a
    obtain ⟨⟨row,b⟩,a⟩ := a
    rw [exchanges,compress_cons,ih,encodeFrom]

theorem private_eq {m k : ℕ} (y : Bits (k+m)) :
    (List.ofFn y).drop m = List.ofFn (privateIndex (m := m) y) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [privateIndex,List.ofFn_succ,List.drop_succ_cons]
    exact ih (Fin.tail y)

variable {X : Type} {r m : X → ℕ} {u : X → Word} {t : X → Transcript}
    {N : X → NodeSpec} {y : ∀ x, Bits (N x).inputWidth} {z : ∀ x, Bits (N x).seedWidth}

theorem collect (input : Fits r u) (M : Computes r u (digits m)) (P : History r u t) :
    History r u (fun x => compress (m x) (t x)) := by
  let q := fun i : Range m => i.1
  have h := room input M
  have J := times h (number h 2) (V19CircuitProofTable.index input M)
  have V := (V19RoutineProofPair.tail h).seq (P.restrict q)
  have B := (V19HonestProofPeek.read h V J).2
  have A := (V19HonestProofPeek.read h V (plus h J (number h 1))).1
  have L := table input M
    (f := fun x i => item ((get (t x) (2*i.val+1)).1,(get (t x) (2*i.val)).2))
    (cat h (wrap h A) (wrap h B))
  refine make input (numEq M (fun _ => List.length_ofFn.symm)) (L.output ?_)
  intro x
  rw [body,compress,List.ofFn_eq_map,List.flatMap_map]

theorem label (input : Fits r u) (D : Spec r u N) (Y : Computes r u (fun x => List.ofFn (y x)))
    (Z : Computes r u (fun x => List.ofFn (z x))) :
    Computes r u (fun x => List.ofFn ((N x).label (y x) (z x))) :=
  (cat input Z (V19HonestProofToeplitz.matrix input Z Y D.hash)).output
    (fun _ => (NodeSpec.label_wire ..).symm)

theorem observe (input : Fits r u) (D : Spec r u N) (Y : Computes r u (fun x => List.ofFn (y x)))
    (Z : Computes r u (fun x => List.ofFn (z x))) (P : History r u t) :
    Computes r u (fun x => report ((N x).localRun (y x) (z x) (t x))) :=
  V19HonestProofProcess.run input (challenges input D) D.output (number input 0)
    (label input D Y Z) P

theorem completed (input : Fits r u) (D : Spec r u N)
    (Y : Computes r u (fun x => List.ofFn (y x))) (Z : Computes r u (fun x => List.ofFn (z x)))
    (P : History r u t) {a : ∀ x, PublicTranscript (N x).challenges (N x).outputWidth}
    (e : ∀ x, (N x).localRun (y x) (z x) (t x) = .complete (a x)) :
    Node r u (fun x => (N x).record (y x) (z x) (a x)) := by
  have M := challenges input D
  have A := collect input M P
  have L := label input D Y Z
  refine makeNode input (A.output ?_) ((drop input L M).output (fun _ => private_eq _)) Z D.hash
  intro x
  have B := ((N x).localRun_opening _ _ _ _ (e x)).1
  exact congrArg record ((congrArg (compress (N x).challenges) B).trans (compress_eq ..))

end OwfCommit.V19HonestProofCompress
