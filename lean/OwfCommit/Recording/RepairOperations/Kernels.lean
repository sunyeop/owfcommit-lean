import OwfCommit.Recording.RepairOperations.Control

/-! Uniform local estimates and repair calls suffice for the entire
controller. Seeds are encoded in binary, including large seed spaces. -/
namespace OwfCommit.RepairOperation

open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin WordAlgorithmMul
open WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open ProverInitializationTape (Tape)
open ProverInitializationScript (History)
open ProverInitializationRepeat (Info)
open ProverInitializationBind (bind casesInfo)
open WordAlgorithmSum (numEq)
open ResponseSamplerLocal (constant)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r p k T m l g : X → ℕ} {u : X → Word}
  (A : ∀ x, Build (T x) (m x) (l x) (g x) (p x) (k x))

structure EstimateInfo (r : X → ℕ) (u : X → Word) (t : ∀ x, History (k x)) : Prop where
  test : Info r u (fun _ o => [o.isSome]) (fun x => view (A x).estimate) t
  label : Computes r u (digits fun x => (((A x).estimate.output (t x)).map Fin.val).getD 0)

structure Kernels (r : X → ℕ) (u : X → Word) : Prop where
  memory : Computes r u (digits p)
  count : Computes r u (digits T)
  slots : Computes r u (digits m)
  stopBits : Computes r u (digits fun x => (A x).positionBits)
  slotBits : Computes r u (digits fun x => (A x).slotBits)
  seedBits : Computes r u (digits fun x => (A x).seedBits)
  estimateTime : Computes r u (digits fun x => (A x).estimateTime)
  operationTime : Computes r u (digits fun x => (A x).operationTime)
  estimate : ∀ {Y : Type} (a : Y → X) {v : Y → Word} {t : ∀ i, History (k (a i))},
    Fits (fun i => r (a i)) v →
    Computes (fun i => r (a i)) v (fun i => u (a i)) →
    Tape (fun i => r (a i)) v t →
    EstimateInfo (fun i => A (a i)) (fun i => r (a i)) v t
  operation : ∀ {Y : Type} (a : Y → X) {v : Y → Word} {t : ∀ i, History (k (a i))}
      (e : ∀ i, Fin (l (a i))) (c : ∀ i, Fin (m (a i))) (z : ∀ i, Fin (g (a i))),
    Fits (fun i => r (a i)) v →
    Computes (fun i => r (a i)) v (fun i => u (a i)) →
    Computes (fun i => r (a i)) v (digits fun i => (e i).val) →
    Computes (fun i => r (a i)) v (digits fun i => (c i).val) →
    Computes (fun i => r (a i)) v
      (fun i => List.ofFn ((route (A (a i)).seedEq).symm (z i))) →
    Tape (fun i => r (a i)) v t →
    BitResult (fun i => r (a i)) v
      (fun i => (A (a i)).operation (e i) (c i) (z i)) t

variable {A}
private theorem view_bind {d k t : ℕ} {U V : Type}
    (P : MeasuredProgramPlan.Plan U d k) (Q : U → MeasuredProgramPlan.Plan V d k) :
    view (ResponseSamplerLocal.bind P t Q) = (view P).bind t (fun x => view (Q x)) := rfl

theorem Kernels.driver (K : Kernels A r u) (input : Fits r u) : Driver A r u := by
  refine ⟨K.memory,K.count,K.slots,K.stopBits,K.slotBits,K.estimateTime,K.operationTime,?_,?_⟩
  · intro t H
    have S := (K.estimate id input (identity _ _) H).test
    have R := (K.estimate id input (identity _ _) (H.first input K.estimateTime)).test
    exact ProverInitializationBind.bind (b := fun _ (b : Bool) => [b])
      (B := fun x (a : Option (Fin (l x))) => view (constant (d := 2^(p x)) (k := k x) a.isSome))
      input K.estimateTime H S ⟨literal input [false],R.value⟩
  · intro Y a v c t V U C H
    have E := U.seq (K.estimateTime.restrict a)
    have S := K.estimate a V U H
    have R := K.estimate a V U (H.first V E)
    let out := fun i => (A (a i)).estimate.output ((t i).take (A (a i)).estimateTime)
    let tail := fun i => (t i).drop (A (a i)).estimateTime
    let next := fun i (x : Option (Fin (l (a i)))) =>
      view (match x with
      | none => constant (d := 2^(p (a i))) (k := k (a i)) false
      | some e => ResponseSamplerLocal.bind (A (a i)).script.steps.seed 1
          ((A (a i)).operation e (c i)))
    have spec (i : Y) : view ((A (a i)).script.steps.step (c i)) =
        (view (A (a i)).estimate).bind (A (a i)).estimateTime (next i) := by
      rw [Steps.step,view_bind]
      congr 1
      funext x
      cases x <;> rfl
    unfold BitResult
    simp only [spec]
    apply ProverInitializationBind.bind (B := next) (b := fun _ (b : Bool) => [b]) V E H S.test
    change Info _ _ _ (fun i => next i (out i)) tail
    apply casesInfo (o := out) V R.test.value
    · intro Z b e eq
      let f := a ∘ b
      have I := V.restrict b
      have A₀ := U.restrict b
      have Y₀ : Computes (fun i => r (f i)) (fun i => v (b i)) (digits fun i => (e i).val) := by
        apply numEq (R.label.restrict b)
        intro i
        change ((out (b i)).map Fin.val).getD 0 = _
        rw [eq i]
        rfl
      let tap := fun i => tail (b i)
      let z := fun i => (A (f i)).script.steps.seed.output ((tap i).take 1)
      have T₀ := (H.rest V E).restrict b
      have P := A₀.seq (K.memory.restrict f)
      have W := A₀.seq (K.seedBits.restrict f)
      let lab := fun i => route (A (f i)).seedEq
      have first := uniform_draw lab I P W T₀
      have second := uniform_draw lab I P W (T₀.first I (number I 1))
      have info : Info (fun i => r (f i)) (fun i => v (b i))
          (fun i z => List.ofFn ((lab i).symm z))
          (fun i => view (A (f i)).script.steps.seed) tap := ⟨first.1,first.2⟩
      simp only [eq,next]
      exact ProverInitializationBind.bind (b := fun _ (b : Bool) => [b]) (B := fun i s => view ((A (f i)).operation (e i) (c (b i)) s))
        I (number I 1) T₀ info
        (K.operation f e (fun i => c (b i)) z I A₀ Y₀ (C.restrict b) second.2
          (T₀.rest I (number I 1)))
    · intro Z b eq
      simp only [eq,next]
      exact off (V.restrict b)

end
end OwfCommit.RepairOperation
