import OwfCommit.Recording.RepairOperations.Access
import OwfCommit.Recording.RepairOperations.Count

/-! Replay the public number of cycles at the selected slot. -/
namespace OwfCommit.RepairOperation

open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin WordAlgorithmGrowth
open WordAlgorithmFlush WordAlgorithmRelease WordAlgorithmMul
open MeasuredProgramPlan (Plan)
open ResponseSamplerData (Access Serves)
open ResponseSamplerCompose (thenDo fixed)
open ResponseSamplerOption (encode)
open ResponseSamplerLocal (constant bind)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false

open ResponseSamplerLoop (loop)
variable {X : Type} {r p k T m l g : X → ℕ} {u : X → Word}
  (A : ∀ x, Build (T x) (m x) (l x) (g x) (p x) (k x))

variable {A}

theorem Available.run (H : Available A r u) {Y : Type} {s : Y → ℕ} {v : Y → Word}
    (a : Y → X) (B : Access r u s v a)
    (j : ∀ i, Fin (T (a i))) (J : Computes s v (digits fun i => (j i).val))
    (tape : ∀ i, Fin (T (a i)) → Fin (m (a i)))
    (read : ∀ {Z : Type} {t : Z → ℕ} {w : Z → Word} (p : Z → Y) (b : ∀ i, Fin (T (a (p i)))),
      Access s v t w p → Computes t w (digits fun i => (b i).val) →
      Computes t w (digits fun i => (tape (p i) (b i)).val)) :
    Serves s v (fun i => (A (a i)).script.steps.run true (T (a i)) (tape i) (j i))
      (fun i => (A (a i)).script.steps.time (T (a i))) (fun _ b => [b]) := by
  let P := fun i => (A (a i)).script.steps
  let q := fun i => (j i).val
  let spare := fun i => (T (a i) - q i) * (P i).cost
  have clock (i) : (A (a i)).script.steps.time (T (a i)) =
      (j i).val * (P i).cost + ((P i).estimateTime + spare i) := by
    change (P i).time _ = _
    have eq := Nat.sub_add_cancel (j i).isLt.le
    have h := congrArg (· * (P i).cost) eq
    rw [Nat.add_mul] at h
    simp only [Steps.time,spare,q]
    omega

  have K := B.get H.width
  have S : Computes s v (digits fun i => (P i).cost) :=
    plus B.fit (B.get H.estimateTime) (plus B.fit (number B.fit 1) (B.get H.operationTime))
  have F : Serves s v (fun i => loop true (P i).cost (fun k b =>
      if b then (P i).atIndex (tape i) k else constant false) (q i))
      (fun i => q i*(P i).cost) (fun _ b => [b]) := by
    apply counted (step := fun i => (P i).atIndex (tape i)) B.fit J K S
    intro Z t w p b C le I
    let idx := fun i => (⟨b i,(le i).trans (j (p i)).isLt⟩ : Fin (T (a (p i))))
    have g' (i) : b i < T (a (p i)) := (idx i).isLt
    simp only [Steps.atIndex,dite_eq_left (g' _)]
    exact H.step _ _ (B.trans C) (read p idx C I)
  simp only [Steps.counted,clock]
  apply thenDo _ F K (times B.fit J S)
  intro Z t w p h C _ _ O
  simp only [Steps.atStop]
  apply choosePlan O
  case no => exact fixed (literal C.fit [false])
  let R := B.trans C
  apply thenDo _ (H.estimate.pull R) (R.get H.width) (R.get H.estimateTime)
  intro M r' u' b h' L _ _ E
  apply fixed
  apply (WordAlgorithmSlice.take L.fit E (number L.fit 1)).output
  intro i
  cases eq : (A (a (p (b i)))).estimate.output (h' i) <;> rfl

theorem Available.withInput (H : Available A r u) (fit : Fits r u) :
    Serves r u (fun x => (A x).script.plan) (fun x => (A x).script.time)
      (fun _ b => [b]) := by
  have stop : Serves r u (fun x => (A x).script.stop) (fun _ => 1)
      (fun _ j => digits (fun _ : Unit => j.val) ()) := by
    constructor
    · intro Y s v a h B S _
      exact (uniform_draw (h := h) (fun i => route (A (a i)).positionEq)
        B.fit (B.get H.memory) (B.get H.stopBits) ⟨B.get H.width,S.count,S.data⟩).1
    · intro Y s v a h B S _
      exact uniform_position (h := h) (fun i => (A (a i)).positionEq)
        B.fit (B.get H.memory) (B.get H.stopBits) (B.get H.count) ⟨B.get H.width,S.count,S.data⟩
  have tapes : Serves r u (fun x => (A x).script.tape) (fun _ => 1)
      (fun x t => List.ofFn ((tapeRoute (T x) (A x).slotEq).symm t)) := by
    constructor
    · intro Y s v a h B S _
      exact (uniform_draw (h := h) (fun i => tapeRoute (T (a i)) (A (a i)).slotEq)
        B.fit (B.get H.memory) (times B.fit (B.get H.count) (B.get H.slotBits))
        ⟨B.get H.width,S.count,S.data⟩).1
    · intro Y s v a h B S _
      exact (uniform_draw (h := h) (fun i => tapeRoute (T (a i)) (A (a i)).slotEq)
        B.fit (B.get H.memory) (times B.fit (B.get H.count) (B.get H.slotBits))
        ⟨B.get H.width,S.count,S.data⟩).2
  simp only [Script.plan,Script.time]
  have one : Computes r u (digits fun _ => 1) := number fit 1
  apply thenDo _ stop H.width one
  intro Y s v a h B _ _ J
  apply thenDo _ (tapes.pull B) (B.get H.width) (number B.fit 1)
  intro Z t w p z C S _ _
  apply H.run _ (B.trans C) _ (C.get J)
  intro V q y i j D I
  let R := (B.trans C).trans D
  exact uniform_slot (h := fun l => z (i l)) (fun l => (A (a (p (i l)))).slotEq) j
    D.fit (R.get H.memory) (R.get H.slotBits) (R.get H.count) (R.get H.slots)
    I ⟨R.get H.width,D.get S.count,D.get S.data⟩

theorem Available.pull (H : Available A r u) {Y : Type} {s : Y → ℕ} {v : Y → Word}
    {a : Y → X} (B : Access r u s v a) : Available (fun i => A (a i)) s v where
  memory := B.get H.memory
  width := B.get H.width
  count := B.get H.count
  slots := B.get H.slots
  stopBits := B.get H.stopBits
  slotBits := B.get H.slotBits
  seedBits := B.get H.seedBits
  estimateTime := B.get H.estimateTime
  operationTime := B.get H.operationTime
  estimate := H.estimate.pull B
  operation _ e c z R := H.operation _ e c z (B.trans R)

theorem Available.serves (H : Available A r u) :
    Serves r u (fun x => (A x).script.plan) (fun x => (A x).script.time)
      (fun _ b => [b]) where
  command _ h B := ((H.pull B).withInput B.fit).command id h (Access.same B.fit)
  output _ h B := ((H.pull B).withInput B.fit).output id h (Access.same B.fit)

end
end OwfCommit.RepairOperation
