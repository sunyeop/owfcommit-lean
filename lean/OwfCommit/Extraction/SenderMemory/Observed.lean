import OwfCommit.Extraction.SenderMemory.Actual
import OwfCommit.Opening.SenderCircuit.Observer
import OwfCommit.Opening.SenderCircuit.Uniform
import OwfCommit.Extraction.SenderMemory.Script

/-! Static sender words and the phase predicate on the read environment. -/
namespace OwfCommit.SenderMemoryObserved
open ClassicalInteraction SenderMachine
open SenderMemoryActual (readWord measured prepareWord)
open SenderMemoryDilation (operation_blank)
open SenderMemoryReflect (signal)
open SenderMemorySign (Uniform)
open SenderMemoryScript (Static)
open StackProgramCode StackProgramUnary WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin WordAlgorithmRelease
open WordAlgorithmTrace (record)
open RoundSchedulePlan (pad)
open FiniteGateSet (basis)
open WordAlgorithmBit (byBit)
noncomputable section
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n : X → ℕ} {u c : X → Word} {t : X → Transcript} {pol : X → Bool}
  (P : BitProtocol) (H : Program) (input : Fits r u)
  (N : Computes r u (digits n)) (T : Computes r u (fun i => record (t i))) (C : Computes r u c)

include input N T C in
theorem prepare : Static r u (p := fun i => width H (n i))
    (fun i => prepareWord H (n i) (t i) (c i)) := by
  obtain ⟨E,A,_⟩ := SenderCircuitCode.prepare H input N T C
  exact ⟨fun x => operation_blank H _ _,E,A⟩
include input N T C in
theorem gates : Static r u (p := fun i => width H (n i))
    (fun i => readWord H (n i) (t i) (c i)) := by
  obtain ⟨E,A,_⟩ := SenderCircuitCode.read H input N T C
  exact ⟨fun x => operation_blank H _ _,E,A⟩

theorem same {m : ℕ} (b : Bits m) : pad m b = b := by
  funext i
  simp [pad]

include N T C in
theorem sign (Pol : Computes r u (fun i => [pol i])) :
    Uniform r u (p := fun i => width H (n i)+(readWord H (n i) (t i) (c i)).env)
      (fun i => signal (measured P H (n i) (t i) (c i)).flag (pol i)) := by
  intro Y s z f y h a v q
  have grow := size h a
  have M := v.seq ((N.restrict f).raise grow)
  have U := v.seq ((T.restrict f).raise grow)
  have B := v.seq ((C.restrict f).raise grow)
  have O := v.seq ((Pol.restrict f).raise grow)
  have E := (SenderCircuitUniform.sizes H h M).1
  let tail := fun i => y i ∘ Fin.natAdd (width H (n (f i)))
  have Yc : Computes s z (fun i => List.ofFn (tail i)) := by
    apply (WordAlgorithmSlice.drop h q E).output
    intro i
    apply List.ext_getElem
    · simp [tail]
    · intro j e e'
      rw [List.getElem_drop,List.getElem_ofFn,List.getElem_ofFn]
      rfl
  have seen := SenderCircuitObserver.read H tail h M U B Yc
  have out : Computes s z (fun i =>
      [(measured P H (n (f i)) (t (f i)) (c (f i))).flag (basis _ (tail i))]) := by
    apply seen.output
    intro i
    dsimp only
    rw [same]
    rfl
  have neg := byBit h O (literal h [false]) (literal h [true])
  apply (byBit h out O neg).output
  intro i
  dsimp only [signal,tail]
  have aux (a b : Bool) : (if a then [b] else if b then [false] else [true]) = [a == b] := by
    cases a <;> cases b <;> rfl
  exact aux _ _

end
end OwfCommit.SenderMemoryObserved
