import OwfCommit.Protocol.HonestImplementation.Cases
import OwfCommit.Protocol.HonestImplementation.Public

/-! Random access with empty defaults. Transcript length is tested separately whenever absence matters. -/
namespace OwfCommit.HonestImplementationPeek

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
open WordAlgorithmArray (front)
open WordAlgorithmGather (same every histories)
open HonestImplementationPrefix (entryAt)
open HonestImplementationExecute (Engine provided adapt)
open HonestImplementationPrimitives (Ops)
open HonestImplementationCases (Some Bit byTest andThen casesOf defaultCase bindFlag flag yes no)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def get (t : Transcript) (j : ℕ) : Message × Message := (t.drop j).headD ([],[])

theorem get_eq (t : Transcript) (j : ℕ) : entryAt (body t) j = get t j := by
  rw [entryAt,WordAlgorithmScan.next,WordAlgorithmTrace.skip_drop,get]
  cases t.drop j with
  | nil => rfl
  | cons a s =>
    rw [WordAlgorithmTrace.body_cons,WordAlgorithmScan.left,WordAlgorithmScan.right,
      WordAlgorithmScan.left]
    rfl

theorem get_of_some {t : Transcript} {j : ℕ} {a : Message × Message} (h : t[j]? = some a) :
    get t j = a := by
  rw [get,List.headD_eq_head?_getD,List.head?_drop,h]
  rfl

theorem get_some (t : Transcript) (j : ℕ) (h : j < t.length) :
    t[j]? = some (get t j) := by
  rw [List.getElem?_eq_getElem h,get,List.drop_eq_getElem_cons h]
  rfl

theorem next (t : Transcript) (n j : ℕ) : get (t.drop n) j = get t (n+j) := by
  rw [get,get,List.drop_drop]

theorem drop_two (t : Transcript) (n : ℕ) :
    (t.drop n).drop 2 = t.drop (n+2) := List.drop_drop

def single (w : Word) := w.headD false

theorem one_eq (w : Word) (h : w.length = 1) : w = [single w] := by
  rcases w with _|⟨b,(_|⟨a,v⟩)⟩ <;> first | rfl | simp at h

theorem len_eq (n : ℕ) (w : Word) : (decodeBits n w).isSome = decide (w.length = n) := by
  by_cases h : w.length = n <;> simp [decodeBits,h]

variable {X : Type} {r n : X → ℕ} {u v : X → Word} {t : X → Transcript}

theorem read (input : Fits r u) (T : History r u t) (N : Computes r u (digits n)) :
    Computes r u (fun x => (get (t x) (n x)).1) ∧ Computes r u (fun x => (get (t x) (n x)).2) := by
  have V := content input T
  have J := times input (number input 2) N
  exact ⟨(field input V J).output (fun _ => congrArg Prod.fst (get_eq ..)),
    (field input V (plus input J (number input 1))).output (fun _ => congrArg Prod.snd (get_eq ..))⟩

theorem test (input : Fits r u) (N : Computes r u (digits n)) (V : Computes r u v) :
    Some r u (fun x => decodeBits (n x) (v x)) :=
  (natEq input (len input V) N).output (fun _ => congrArg (fun b => [b]) (len_eq ..).symm)

theorem at_head (input : Fits r u) (V : Computes r u v) :
    Bit r u (fun x => single (v x)) := front input V

theorem if_empty (input : Fits r u) (V : Computes r u v) :
    Bit r u (fun x => (v x).isEmpty) := by
  apply (same input V (literal input [])).output
  intro x
  change [v x == []] = [(v x).isEmpty]
  cases v x <;> rfl

end OwfCommit.HonestImplementationPeek
