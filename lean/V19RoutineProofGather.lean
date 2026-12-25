import V19HonestProofForest

/-! Combine arbitrary finite families of messages, tests and histories without introducing additional length assumptions. -/
namespace OwfCommit.V19RoutineProofGather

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
open V19HonestProofToeplitz (asBits view)
open V19RoutineProofFold (fold)
open V19HonestProofPrimitives (Ops)
open TreeOpeningCodec (unary transcript firstEncode treeEncode)
open V19RoutineProofScan (prefixLen)
open V19HonestProofPrefix
open V19HonestProofNode (Node count trimWord)
open V19RoutineProofArray (front)
open V19HonestProofCursor (Cursor code left right ltail rtail tag arity run execute merge beginAt forest sub)
open V19HonestProofForest (nodes)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def gather {α : Type} {a : ℕ} (v : Fin a → List α) := (List.ofFn v).flatten

theorem flat {α : Type} {a : ℕ} (v : Fin a → List α) :
    gather v = (List.finRange a).flatMap v := by rw [gather,List.ofFn_eq_map,List.flatMap_def]

theorem measure {α : Type} {a : ℕ} (v : Fin a → List α) :
    (gather v).length = ∑ i, (v i).length := by
  simp [gather,List.length_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_def]

theorem via {α β : Type} {a : ℕ} (v : Fin a → List α) (g : α → List β) :
    (gather v).flatMap g = gather (fun i => (v i).flatMap g) := by
  rw [flat,flat,List.flatMap_assoc]

theorem vector {a : ℕ} (v : Fin a → Word) : encodeVector id v = gather v := by
  rw [vector_flat,flat]
  rfl

theorem size_record (t : Transcript) :
    (record t).length = t.length + (body t).length + 1 := by
  rw [record,pack_len,Nat.add_assoc]

theorem size_cat (s t : Transcript) :
    (record (s++t)).length+1 = (record s).length+(record t).length := by
  rw [size_record,size_record,size_record,List.length_append,V19RoutineProofTrace.body_append,
    List.length_append]
  omega

theorem size_many {a : ℕ} (v : Fin a → Transcript) :
    (record (gather v)).length + a = (∑ i, (record (v i)).length) + 1 := by
  simp only [size_record,measure,body,via,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  omega

variable {X : Type} {r n : X → ℕ} {u : X → Word}

theorem words (input : Fits r u) (N : Computes r u (digits n))
    {w : ∀ x, Fin (n x) → Word} (W : Given r u n w) :
    Computes r u (fun x => gather (w x)) :=
  (table input N W).output fun _ => (flat _).symm

theorem histories (input : Fits r u) (N : Computes r u (digits n))
    {t : ∀ x, Fin (n x) → Transcript}
    (T : History (source n r) (extended n u) (fun i => t i.1 i.2)) :
    History r u (fun x => gather (t x)) := by
  have h := room input N
  have L := V19RoutineProofSum.sum input N (f := fun x i => (t x i).length) (sizeOfTrace h T)
  have B := words input N (w := fun x i => body (t x i)) (content h T)
  apply make input (numEq L (fun _ => (measure _).symm))
  apply B.output
  intro x
  exact (via _ item).symm

theorem flag_eq (v : List Bool) :
    decide (v = List.replicate v.length true) = v.all id := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    cases a <;> simp [List.replicate_succ,ih]

theorem every (input : Fits r u) (N : Computes r u (digits n))
    {b : ∀ x, Fin (n x) → Bool}
    (H : Computes (source n r) (extended n u) (fun i => [b i.1 i.2])) :
    Computes r u (fun x => [(List.ofFn (b x)).all id]) := by
  have W := V19RoutineProofTable.bits input N (g := b) H
  apply (V19RoutineProofEqual.words input W (uniformBits input N true)).output
  intro x
  exact congrArg (fun z => [z]) (by simpa only [List.length_ofFn] using flag_eq (List.ofFn (b x)))

theorem same (input : Fits r u) {v w : X → Word} (V : Computes r u v) (W : Computes r u w) :
    Computes r u (fun x => [v x == w x]) :=
  (V19RoutineProofEqual.words input V W).output fun _ =>
    congrArg (fun z => [z]) (Bool.eq_iff_iff.mpr (by simp))

end OwfCommit.V19RoutineProofGather
