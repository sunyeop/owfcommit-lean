import OwfCommit.Protocol.HonestImplementation.Forest

/-! Combine arbitrary finite families of messages, tests and histories without introducing additional length assumptions. -/
namespace OwfCommit.WordAlgorithmGather

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open FairTapeMachine (WidthCode WidthProgram)
open GateArithmeticTable (room lift index source extended)
open WordAlgorithmSum (logTwo numEq testLt modulo)
open GateArithmeticPacket (cat)
open TwoPhaseCommitment InteractiveHashing HonestOpening
open HonestImplementationBits
open WordAlgorithmVector (eqWord)
open WordAlgorithmPredicate
open IndexedHashCircuitValid (sized of_sized)
open GraphWire (readUnary takeExact parseFrame frame)
open WordAlgorithmEqual (words)
open WordAlgorithmFrame
open WordAlgorithmScan (skip past scan wrap field)
open GraphWire (encodeVector parseVector)
open WordAlgorithmFields
open WordAlgorithmTrace (record body item)
open WordAlgorithmHistory (History sizeOfTrace content make headPart tailPart singleton concat)
open HonestImplementationToeplitz (asBits view)
open WordAlgorithmFold (fold)
open HonestImplementationPrimitives (Ops)
open TreeOpeningCodec (unary transcript firstEncode treeEncode)
open WordAlgorithmScan (prefixLen)
open HonestImplementationPrefix
open HonestImplementationNode (Node count trimWord)
open WordAlgorithmArray (front)
open HonestImplementationCursor (Cursor code left right ltail rtail tag arity run execute merge beginAt forest sub)
open HonestImplementationForest (nodes)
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
  rw [size_record,size_record,size_record,List.length_append,WordAlgorithmTrace.body_append,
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
  have L := WordAlgorithmSum.sum input N (f := fun x i => (t x i).length) (sizeOfTrace h T)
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
  have W := WordAlgorithmTable.bits input N (g := b) H
  apply (WordAlgorithmEqual.words input W (uniformBits input N true)).output
  intro x
  exact congrArg (fun z => [z]) (by simpa only [List.length_ofFn] using flag_eq (List.ofFn (b x)))

theorem same (input : Fits r u) {v w : X → Word} (V : Computes r u v) (W : Computes r u w) :
    Computes r u (fun x => [v x == w x]) :=
  (WordAlgorithmEqual.words input V W).output fun _ =>
    congrArg (fun z => [z]) (Bool.eq_iff_iff.mpr (by simp))

end OwfCommit.WordAlgorithmGather
