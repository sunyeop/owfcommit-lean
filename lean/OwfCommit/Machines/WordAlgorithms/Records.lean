import OwfCommit.Machines.WordAlgorithms.Fields

/-! Construct and inspect fixed arrays, including checks for malformed array prefixes. -/
namespace OwfCommit.WordAlgorithmRecords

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
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n : X → ℕ} {u w : X → Word} {v : ∀ x, Fin (n x) → Word}

theorem build (input : Fits r u) (N : Computes r u (digits n)) (V : Given r u n v) :
    Computes r u (fun x => fields (v x)) :=
  (table input N (f := fun x i => frame (v x i)) (wrap (room input N) V)).output
    (fun _ => (fields_eq _).symm)

theorem project (input : Fits r u) (V : Computes r u (fun x => fields (v x) ++ w x))
    {i : ∀ x, Fin (n x)} (J : Computes r u (digits fun x => (i x).val)) :
    Computes r u (fun x => v x (i x)) :=
  (field input V J).output (fun _ => nth _ _ _)

theorem get (input : Fits r u) (V : Computes r u (fun x => fields (v x)))
    {i : ∀ x, Fin (n x)} (J : Computes r u (digits fun x => (i x).val)) :
    Computes r u (fun x => v x (i x)) :=
  project (w := fun _ => []) input (V.output fun _ => (List.append_nil _).symm) J

theorem remainder (input : Fits r u) (N : Computes r u (digits n))
    (V : Computes r u (fun x => fields (v x) ++ w x)) : Computes r u w :=
  (scan input V N).output (fun _ => after _ _)

theorem reconstruct (input : Fits r u) (N : Computes r u (digits n)) (W : Computes r u w) :
    Computes r u (fun x => fields (guess (n x) (w x))) := by
  have h := room input N
  exact build input N (field h ((WordAlgorithmPair.tail h).seq
    (W.restrict fun i : Range n => i.1)) (GateArithmeticTable.index input N))

theorem parses (input : Fits r u) (N : Computes r u (digits n)) (W : Computes r u w) :
    Computes r u (fun x => [(parseVector parseFrame (n x) (w x)).isSome]) := by
  apply (words input W (cat input (reconstruct input N W) (scan input W N))).output
  intro x
  rw [parse_eq]
  split
  · rename_i e
    exact congrArg (fun b => [b]) (decide_eq_true e)
  · rename_i e
    exact congrArg (fun b => [b]) (decide_eq_false e)

end OwfCommit.WordAlgorithmRecords
