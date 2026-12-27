import OwfCommit.Protocol.HonestImplementation.Progress

/-! Evaluate process from the last pivot towards the first, preserving the earliest abort or pending response. -/
namespace OwfCommit.HonestImplementationPivots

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
open HonestImplementationCases (Bit Some byTest defaultCase flag yes no)
open HonestImplementationPeek (single)
open HonestImplementationRow (row_unique tail_row)
open NativeHonestTree (Progress process NodeSpec exchanges)
open HonestImplementationSpec (Spec)
open HonestImplementationRules (challenges)
open HonestImplementationProgress (examine report finish advance)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def tailBits {m k : ℕ} (j : ℕ) (y : Bits (k+m)) : Bits (k+j) :=
  fun i => (List.ofFn y)[m-j+i.val]?.getD false

theorem suffix {m k j : ℕ} (y : Bits (k+m)) (le : j ≤ m) :
    (List.ofFn y).drop (m-j) = List.ofFn (tailBits (m := m) (k := k) j y) := by
  apply List.ext_getElem
  · simp only [List.length_drop,List.length_ofFn]
    omega
  · intro i h l
    have e : m-j+i < (List.ofFn y).length := by
      rw [List.length_ofFn] at l ⊢
      omega
    simp only [List.getElem_drop,List.getElem_ofFn,tailBits,List.getElem?_eq_getElem e]
    rfl

theorem tail_next {m k j : ℕ} (y : Bits (k+m)) (lt : j < m) :
    Fin.tail (tailBits (m := m) (k := k) (j+1) y) = tailBits (m := m) (k := k) j y := by
  funext i
  change (List.ofFn y)[m-(j+1)+(i.val+1)]?.getD false = (List.ofFn y)[m-j+i.val]?.getD false
  rw [show m-(j+1)+(i.val+1) = m-j+i.val by omega]

def stage {m k : ℕ} (p : ℕ) (y : Bits (k+m)) (t : Transcript) (j : ℕ) :=
  report (process j k (p+(m-j)) (tailBits (m := m) (k := k) j y) (t.drop (2*(m-j))))

variable {m k : ℕ} (p : ℕ) (y : Bits (k+m)) (t : Transcript)

theorem initial : stage p y t 0 = [(t.drop (2*m)).isEmpty] := by
  simp only [stage,Nat.sub_zero]
  cases t.drop (2*m) <;> rfl

theorem next (j : ℕ) (lt : j < m) :
    stage p y t (j+1) =
      advance (examine (k+j) (p+(m-(j+1))) (tailBits (m := m) (k := k) (j+1) y)
        (t.drop (2*(m-(j+1))))) (stage p y t j) := by
  rw [stage,HonestImplementationProgress.step,List.drop_drop,tail_next y lt,stage]
  rw [show p+(m-(j+1))+1 = p+(m-j) by omega, show 2*(m-(j+1))+2 = 2*(m-j) by omega]

theorem last : stage p y t m = report (process m k p y t) := by
  have e : tailBits (m := m) (k := k) m y = y := by
    apply List.ofFn_injective
    rw [← suffix y le_rfl,Nat.sub_self,List.drop_zero]
  simp [stage,e]

theorem bounded (j : ℕ) : (stage p y t j).length ≤ 2 :=
  HonestImplementationProgress.small ..

end OwfCommit.HonestImplementationPivots
