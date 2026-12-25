import V19EndProofActual
import V19SendProofObserver
import V19SendProofUniform
import V19EndProofScript

/-! Static sender words and the phase predicate on the read environment. -/
namespace OwfCommit.V19EndProofObserved
open ClassicalInteraction V19UniformSender
open V19EndProofActual (readWord measured prepareWord)
open V19EndProofDilation (operation_blank)
open V19EndProofReflect (signal)
open V19EndProofSign (Uniform)
open V19EndProofScript (Static)
open V19StackProofCode V19StackProofUnary V19RoutineProofCalc V19RoutineProofGrowth
open V19RoutineProofJoin V19RoutineProofRelease
open V19RoutineProofTrace (record)
open V19ScheduleProofPlan (pad)
open V19FiniteGateSet (basis)
open V19RoutineProofBit (byBit)
noncomputable section
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n : X → ℕ} {u c : X → Word} {t : X → Transcript} {pol : X → Bool}
  (P : BitProtocol) (H : Program) (input : Fits r u)
  (N : Computes r u (digits n)) (T : Computes r u (fun i => record (t i))) (C : Computes r u c)

include input N T C in
theorem prepare : Static r u (p := fun i => width H (n i))
    (fun i => prepareWord H (n i) (t i) (c i)) := by
  obtain ⟨E,A,_⟩ := V19SendProofCode.prepare H input N T C
  exact ⟨fun x => operation_blank H _ _,E,A⟩
include input N T C in
theorem gates : Static r u (p := fun i => width H (n i))
    (fun i => readWord H (n i) (t i) (c i)) := by
  obtain ⟨E,A,_⟩ := V19SendProofCode.read H input N T C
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
  have E := (V19SendProofUniform.sizes H h M).1
  let tail := fun i => y i ∘ Fin.natAdd (width H (n (f i)))
  have Yc : Computes s z (fun i => List.ofFn (tail i)) := by
    apply (V19RoutineProofSlice.drop h q E).output
    intro i
    apply List.ext_getElem
    · simp [tail]
    · intro j e e'
      rw [List.getElem_drop,List.getElem_ofFn,List.getElem_ofFn]
      rfl
  have seen := V19SendProofObserver.read H tail h M U B Yc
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
end OwfCommit.V19EndProofObserved
