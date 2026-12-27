import OwfCommit.Protocol.HonestImplementation.Primitives

/-! Total projections for a wire transcript and a node record. Canonical prefixes are read exactly, even with arbitrary trailing bytes. -/
namespace OwfCommit.HonestImplementationPrefix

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
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

theorem vector_flat {α : Type} (g : α → Word) {n : ℕ} (v : Fin n → α) :
    encodeVector g v = (List.finRange n).flatMap (fun i => g (v i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ,List.flatMap_cons,List.flatMap_map]
    exact congrArg (g (v 0) ++ ·) (ih (Fin.tail v))

theorem vector_eq {α : Type} (g : α → Word) {n : ℕ} (v : Fin n → α) :
    encodeVector g v = (List.ofFn v).flatMap g := by
  rw [vector_flat,List.ofFn_eq_map,List.flatMap_map]

theorem transcript_eq (t : Transcript) : transcript t = record t := by
  rw [transcript,vector_eq,List.ofFn_get]
  simp [record,pack,unary,ones,body,List.append_assoc]
  rfl

def trim (w : Word) := w.drop (leading w+1)

theorem leading_prefix (n : ℕ) (v : Word) : leading (unary n ++ v) = n := by
  simpa [pack,ones,unary,List.append_assoc] using leading_pack n v

theorem trim_prefix (n : ℕ) (v : Word) : trim (unary n ++ v) = v := by
  rw [trim,leading_prefix]
  exact List.drop_left' (by simp [unary])

def entryAt (w : Word) (i : ℕ) : Message × Message :=
  (value (skip w (2*i)),value (skip w (2*i+1)))

def messages (w : Word) : Transcript :=
  List.ofFn fun i : Fin (leading w) => entryAt (trim w) i.val

def pastMessages (w : Word) := skip (trim w) (2*leading w)

theorem entries_append (t : Transcript) (v : Word) :
    (List.ofFn fun i : Fin t.length => entryAt (body t ++ v) i.val) = t ∧
      skip (body t ++ v) (2*t.length) = v := by
  induction t with
  | nil => exact ⟨rfl,rfl⟩
  | cons e t ih =>
    rw [WordAlgorithmTrace.body_cons,List.append_assoc,List.append_assoc,List.length_cons,
      Nat.mul_succ,show 2*t.length+2 = 2*t.length+1+1 from rfl,past,past]
    refine ⟨?_,ih.2⟩
    rw [List.ofFn_succ]
    apply congrArg₂ List.cons
    · simp [entryAt,past]
    · convert ih.1 using 2
      funext i
      simp only [entryAt,Fin.val_succ,Nat.mul_succ,show ∀ a : ℕ, a+2 = a+1+1 from fun _ => rfl,past]

theorem messages_append (t : Transcript) (v : Word) :
    messages (transcript t ++ v) = t ∧ pastMessages (transcript t ++ v) = v := by
  have h : transcript t ++ v = unary t.length ++ (body t ++ v) := by
    simp [transcript_eq,record,pack,ones,unary,List.append_assoc]
  simp only [h,messages,pastMessages,leading_prefix,trim_prefix]
  exact entries_append t v

def nextIndex (w : Word) := pastMessages w
def nextSeed (w : Word) := WordAlgorithmFrame.rest (nextIndex w)
def nextCount (w : Word) := WordAlgorithmFrame.rest (nextSeed w)
def node (w : Word) : NodeRecord :=
  ⟨messages w,value (nextIndex w),value (nextSeed w),leading (nextCount w)⟩
def pastNode (w : Word) := trim (nextCount w)

theorem node_append (p : NodeRecord) (v : Word) :
    node (TreeOpeningCodec.record p ++ v) = p ∧ pastNode (TreeOpeningCodec.record p ++ v) = v := by
  simp only [TreeOpeningCodec.record,node,pastNode,nextCount,nextSeed,nextIndex,List.append_assoc,
    (messages_append ..).1,(messages_append ..).2,WordAlgorithmScan.right,WordAlgorithmScan.left,
    trim_prefix,leading_prefix]
  simp

theorem trim_size (v : Word) : (trim v).length ≤ v.length := by simp [trim]
theorem rest_size (v : Word) : (WordAlgorithmFrame.rest v).length ≤ v.length := by
  simp [WordAlgorithmFrame.rest]
theorem past_size (v : Word) : (pastNode v).length ≤ v.length :=
  (trim_size _).trans ((rest_size _).trans ((rest_size _).trans
    ((WordAlgorithmScan.suffix _ _).trans (trim_size _))))

end OwfCommit.HonestImplementationPrefix
