import OwfCommit.Machines.ReversibleTransducerStep
import OwfCommit.OneWayness.UniformInverter

/-! Read a fixed-width OWF result from the reversible transducer snapshot. -/
namespace OwfCommit.ReversibleOWFReadout

open TwoPhaseCommitment UniformWordMachine ReversibleTransducerSemantics
open ReversibleTransducerStep
open ReversibleTransducerLogic (Test eval)

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- Match `ClassicalCode.eval`, including its all-zero result on an absent or short/long output. -/
def evalResult (outWidth : ℕ) (r : Option Result) : Bits outWidth :=
  match r with
  | none => fun _ => false
  | some r => if h : r.output.length = outWidth then
      fun j => r.output[j.val]'(h.symm ▸ j.isLt)
    else fun _ => false

theorem evalResult_classical {d : ℕ → ℕ} (C : UniformInverter.ClassicalCode d) (n : ℕ) (input : Bits n) :
    evalResult (d n) (C.machine.run n (UniformInverter.inputWord n input)) = C.eval n input := rfl

private def haltWire (P : Program) (cap : ℕ) : Fin (width P cap) := coord P cap (pc none)

private def outputWire (P : Program) (cap : ℕ) (i : Fin (cap+1)) (data : Bool) : Fin (width P cap) :=
  coord P cap (cell (outputBank P) i data)

private theorem halt_ne_output (P : Program) (cap : ℕ) (i : Fin (cap+1)) (data : Bool) :
    haltWire P cap ≠ outputWire P cap i data := by
  intro same
  have h := (coord P cap).injective same
  cases h

private theorem outputWire_eq (P : Program) (cap : ℕ) (i j : Fin (cap+1)) (a b : Bool) :
    outputWire P cap i a = outputWire P cap j b ↔ i = j ∧ a = b := by
  simp [outputWire]

private def exactTest (P : Program) (cap outWidth : ℕ) (fits : outWidth ≤ cap) (i : Fin outWidth) :
    Test (width P cap) :=
  let last : Fin (cap+1) := ⟨outWidth-1,by omega⟩
  let next : Fin (cap+1) := ⟨outWidth,by omega⟩
  let datum : Fin (cap+1) := ⟨outWidth-1-i.val,by omega⟩
  ⟨[(haltWire P cap,true),(outputWire P cap last false,true),(outputWire P cap next false,false),
    (outputWire P cap datum true,true)],by
      have hi := i.isLt
      have different : last ≠ next := by
        intro same
        have v := congrArg Fin.val same
        change outWidth-1 = outWidth at v
        omega
      simp [halt_ne_output,outputWire_eq,different]⟩

/-- Each wire copies a single data bit if halted and its two length checks succeed. -/
def readout (P : Program) (cap outWidth : ℕ) (i : Fin outWidth) : List (Test (width P cap)) :=
  if fits : outWidth ≤ cap then [exactTest P cap outWidth fits i] else []

theorem readout_count (P : Program) (cap outWidth : ℕ) (i : Fin outWidth) :
    (readout P cap outWidth i).length ≤ 1 := by
  by_cases h : outWidth ≤ cap <;> simp [readout,h]

theorem readout_arity (P : Program) (cap outWidth : ℕ) (i : Fin outWidth)
    (t : Test (width P cap)) (member : t ∈ readout P cap outWidth i) : t.literals.length ≤ 4 := by
  by_cases h : outWidth ≤ cap <;> simp_all [readout,exactTest]

private theorem readCell_valid (xs : List Bool) (i : ℕ) : readCell xs i false = decide (i < xs.length) := by
  by_cases present : i < xs.length <;> simp [readCell,present]

private theorem read_reversed (xs : List Bool) (k : ℕ) (i : Fin k) (len : xs.length = k) :
    readCell xs (k-1-i.val) true = xs.reverse[i.val]'(by simp [len,i.isLt]) := by
  have hi := i.isLt
  have present : k-1-i.val < xs.length := by omega
  simp only [readCell,List.getElem?_eq_getElem present,ite_true,List.getElem_reverse]
  congr 1
  omega

private theorem test_eval (P : Program) (cap outWidth : ℕ) (fits : outWidth ≤ cap) (i : Fin outWidth)
    (s : Snapshot P) :
    eval [exactTest P cap outWidth fits i] (encode P cap s) =
      (decide (s.label = none) && (decide (outWidth-1 < s.revOutput.length) &&
        (!decide (outWidth < s.revOutput.length) && readCell s.revOutput (outWidth-1-i.val) true))) := by
  simp [eval,Test.eval,exactTest,haltWire,outputWire,encodeWire,bankContents,readCell_valid]

/-- Absent and wrong-length outputs contribute the all-zero bit string. -/
theorem readout_exact (P : Program) (cap outWidth : ℕ) (s : Snapshot P) (fits : s.revOutput.length ≤ cap) :
    (fun j => eval (readout P cap outWidth j) (encode P cap s)) = evalResult outWidth s.result := by
  funext i
  have hi := i.isLt
  by_cases room : outWidth ≤ cap
  · rw [readout,dite_eq_left room,test_eval]
    cases status : s.label with
    | some label => simp [status,Snapshot.result,evalResult]
    | none =>
      by_cases len : s.revOutput.length = outWidth
      · have last : outWidth-1 < outWidth := by omega
        simp [status,Snapshot.result,evalResult,len,last]
        simpa only [List.getElem_reverse,len] using read_reversed s.revOutput outWidth i len
      · by_cases short : s.revOutput.length < outWidth
        · have last : ¬ outWidth-1 < s.revOutput.length := by omega
          simp [status,Snapshot.result,evalResult,len,last]
        · have extra : outWidth < s.revOutput.length := by omega
          simp [status,Snapshot.result,evalResult,len,extra]
  · have len : s.revOutput.length ≠ outWidth := by omega
    cases status : s.label <;> simp [readout,room,eval,Snapshot.result,status,evalResult,len]

end OwfCommit.ReversibleOWFReadout
