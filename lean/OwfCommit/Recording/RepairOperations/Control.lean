import OwfCommit.Recording.RepairOperations.Uniform
import OwfCommit.Recording.RepairOperations.Loop
import OwfCommit.Arguments.Initialization.Bind

/-! Compile the entire variable-length source loop from the two local
routines. The control register has one bit, including on inactive calls. -/
namespace OwfCommit.RepairOperation

open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin WordAlgorithmMul
open WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open ProverInitializationTape (Tape)
open ProverInitializationScript (History)
open ProverInitializationRepeat (Info Clocked)
open ProverInitializationBind (bind byTest)
open VerifierInputList (Commands)
open VerifierInputLoad (gatesOf)
open FiniteGateSet (basis)
open MeasuredProgramPlan (Plan)
open ResponseSamplerLocal (constant)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r p k T m l g : X → ℕ} {u : X → Word}
    {h : ∀ x, History (k x)}

abbrev BitResult (r : X → ℕ) (u : X → Word) {D k : X → ℕ}
    (S : ∀ x, Plan Bool (D x) (k x)) (t : ∀ x, History (k x)) :=
  Info r u (fun _ b => [b]) (fun x => view (S x)) t

theorem off {D : X → ℕ} (input : Fits r u) :
    BitResult r u (fun x => constant (d := D x) (k := k x) false) h :=
  ⟨literal input [false],literal input [false]⟩

private theorem view_ite {D k : ℕ} (x : Bool) (P Q : Plan Bool D k) :
    (if x then view P else view Q) = view (if x then P else Q) := by
  cases x <;> rfl

theorem branch {D : X → ℕ} {S : ∀ x, Plan Bool (D x) (k x)} {z : X → Bool}
    (input : Fits r u) (Z : Computes r u (fun x => [z x])) (out : BitResult r u S h) :
    BitResult r u (fun x => if z x then S x else constant false) h := by
  apply byTest input Z
  · intro Y a yes
    simp only [yes,ite_true]
    exact ProverInitializationBind.restrict out a
  · intro Y a no
    simp only [no,Bool.false_eq_true,ite_false]
    exact off (input.restrict a)

variable (A : ∀ x, Build (T x) (m x) (l x) (g x) (p x) (k x))

structure Driver (r : X → ℕ) (u : X → Word) : Prop where
  memory : Computes r u (digits p)
  count : Computes r u (digits T)
  slots : Computes r u (digits m)
  stopBits : Computes r u (digits fun x => (A x).positionBits)
  slotBits : Computes r u (digits fun x => (A x).slotBits)
  estimateTime : Computes r u (digits fun x => (A x).estimateTime)
  operationTime : Computes r u (digits fun x => (A x).operationTime)
  terminal : ∀ {t : ∀ x, History (k x)}, Tape r u t →
    BitResult r u (fun x => (A x).script.steps.atStop true) t
  cycle : ∀ {Y : Type} (a : Y → X) {v : Y → Word} {c : ∀ i, Fin (m (a i))}
      {t : ∀ i, History (k (a i))},
    Fits (fun i => r (a i)) v →
    Computes (fun i => r (a i)) v (fun i => u (a i)) →
    Computes (fun i => r (a i)) v (digits fun i => (c i).val) →
    Tape (fun i => r (a i)) v t →
    BitResult (fun i => r (a i)) v (fun i => (A (a i)).script.steps.step (c i)) t

variable {A}

theorem Driver.stride (D : Driver A r u) (input : Fits r u) :
    Computes r u (digits fun x => (A x).script.steps.cost) :=
  plus input D.estimateTime (plus input (number input 1) D.operationTime)

theorem Driver.duration (D : Driver A r u) (input : Fits r u) :
    Computes r u (digits fun x => (A x).script.time) :=
  uniform_time A input D.count D.estimateTime D.operationTime

theorem Driver.run (D : Driver A r u) (input : Fits r u)
    (q : ∀ x, Fin (T x)) (Q : Computes r u (digits fun x => (q x).val))
    (tape : ∀ x, Fin (T x) → Fin (m x))
    (read : ∀ {Y : Type} (a : Y → X) {v : Y → Word} {i : ∀ y, Fin (T (a y))},
      Fits (fun y => r (a y)) v →
      Computes (fun y => r (a y)) v (fun y => u (a y)) →
      Computes (fun y => r (a y)) v (digits fun y => (i y).val) →
      Computes (fun y => r (a y)) v (digits fun y => (tape (a y) (i y)).val))
    (H : Tape r u h) :
    BitResult r u (fun x => (A x).script.steps.run true (T x) (tape x) (q x)) h := by
  let stride := fun x => (A x).script.steps.cost
  let n := fun x => (q x).val
  let visit := fun x => (A x).script.steps.visit (tape x)
  have loop : Clocked r u stride n (fun _ b => [b]) visit (fun _ => true) := by
    refine ⟨D.stride input,Q,literal input [true],⟨fun _ => 1,const r 1,fun _ _ _ _ => le_rfl⟩,?_⟩
    intro Y a v j y t V U J le Ybit T₀
    have fit (i) : j i < T (a i) := (le i).trans (q (a i)).isLt
    let index := fun i => (⟨j i,fit i⟩ : Fin (T (a i)))
    have C := read a (i := index) V U J
    have cert := D.cycle a (c := fun i => tape (a i) (index i)) V U C T₀
    simp only [visit,Steps.visit,dite_eq_left (fit _),view_ite]
    exact branch V Ybit cert
  let M := times input Q (D.stride input)
  have first := loop.read input H
  have state := (loop.read input (H.first input M)).value
  have endStep := D.terminal (H.rest input M)
  unfold BitResult
  simp only [Steps.as_loop]
  apply bind input M H first
  exact branch input state endStep

theorem Driver.plan (D : Driver A r u) (input : Fits r u) (H : Tape r u h) :
    BitResult r u (fun x => (A x).script.plan) h := by
  let one := number input 1
  let stop := fun x => (A x).script.stop
  let choice := fun x => (stop x).output ((h x).take 1)
  let tape := fun x => (A x).script.tape
  let slots := fun x => (tape x).output (((h x).drop 1).take 1)
  have Q := uniform_position (fun x => (A x).positionEq) input D.memory D.stopBits D.count
    (H.first input one)
  have head : Info r u (fun x i => List.ofFn ((route (A x).positionEq).symm i))
      (fun x => view (stop x)) h := by
    have out := uniform_draw (fun x => route (A x).positionEq) input D.memory D.stopBits H
    exact ⟨out.1,out.2⟩
  have tail := H.rest input one
  have next : Info r u (fun x s => List.ofFn ((tapeRoute (T x) (A x).slotEq).symm s))
      (fun x => view (tape x)) (fun x => (h x).drop 1) := by
    have out := uniform_draw (fun x => tapeRoute (T x) (A x).slotEq) input D.memory
      (times input D.count D.slotBits) tail
    exact ⟨out.1,out.2⟩
  have read : ∀ {Y : Type} (a : Y → X) {v : Y → Word} {i : ∀ y, Fin (T (a y))},
      Fits (fun y => r (a y)) v →
      Computes (fun y => r (a y)) v (fun y => u (a y)) →
      Computes (fun y => r (a y)) v (digits fun y => (i y).val) →
      Computes (fun y => r (a y)) v (digits fun y => (slots (a y) (i y)).val) := by
    intro Y a v i V U I
    exact uniform_slot (fun y => (A (a y)).slotEq) i V (U.seq (D.memory.restrict a))
      (U.seq (D.slotBits.restrict a)) (U.seq (D.count.restrict a))
      (U.seq (D.slots.restrict a)) I (((tail.first input one).restrict a).rebase U)
  have done := D.run input choice Q slots read (tail.rest input one)
  let run := fun x j s => view ((A x).script.steps.run true (T x) s j)
  exact bind (B := fun x j => (view (tape x)).bind 1 (run x j)) input one H head
    (bind (B := fun x => run x (choice x)) input one tail next done)

end
end OwfCommit.RepairOperation
