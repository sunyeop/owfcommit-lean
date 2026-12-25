import V19AdaptiveProofTrialBuild
import V19AdaptiveProofTrialController

/-! Compile a uniform family of adaptive trials with no external draws
into coherent words. The record retains the fine history and a readable
coarse value. The one-bit variant exposes a verdict to a subsequent
controlled reflection. -/
namespace OwfCommit.V19AdaptiveProofTrial

open ClassicalInteraction
open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofJoin
open V19RoutineProofRelease (literal)
open V19CircuitProofPacket (cat)
open V19DecodeProofList (Commands)
open V19UniformWordMachine (Machine)
open V19GateStream (rawStep)
open V19FlowProofInput (setup fits)
open V19FlowProofEndpoint (device width)
open V19PhysicalWorkspace (Program)
open V19FlowProofPlan (Plan)
open V19FreshProofVerdict (controller)
open V19FreshProofFine (fine)
open V19CoherentProofPad (port zeros)
open V19CoherentProofShape (Setup bank workspace)
open V19PathProofSpec (Realization)
open V19MotionProof (Exact)
open V19ResponderProofData (Serves)
open V19AdaptiveProofTrialBuild (config sizes generate offset assemble)
open V19AdaptiveProofTrialController (data compute ready)
open V19AdaptiveProofTrialLayout (base line realization labels)
export V19AdaptiveProofTrialData (Device Built Tagged zero_port exact_zero same coarse local_read)
export V19AdaptiveProofTrialBuild (reorder)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency false

section Placement

private theorem capacity (B : Setup) : B.k ≤ bank B := by
  rw [bank,V19SelectProofLayer.size_eq]
  by_cases h : B.k = 0
  · simp [h]
  let j : Fin (B.p+B.k) := ⟨0,by omega⟩
  let x := V19AdaptiveOpcode.index (V19FiniteGateSet.stepOf (.x j) false)
  exact Nat.le_mul_of_pos_right _ (Nat.zero_le x.val |>.trans_lt x.isLt)

variable (B : Setup) (M : Machine) {q d : ℕ} (fit : q ≤ B.k)

private def channel (fit : q ≤ B.k) : Fin q ↪ Fin (workspace B M) :=
  (Fin.castLEEmb (fit.trans (capacity B))).trans (line B M)

private theorem space (bound : q ≤ B.k) : base B M + q ≤ workspace B M := by
  have h := bound.trans (capacity B)
  rw [V19CoherentProofShape.work_eq]
  unfold base V19CoherentProofShape.outputs
  omega

private theorem report (P : Bits B.c → V19ScheduleProofPlan.Plan d B.k)
    (out : List (Bits B.k) → Bits q) (x : Bits B.c) (h : List (Bits B.k))
    (len : h.length = B.t) :
    (PermutationDecoder.binary (workspace B M)).symm
        (V19AdaptiveProofTrialLayout.label B M P
          (fun l => V19ScheduleProofPlan.pad (bank B) (out l)) x h) ∘ channel B M fit = out h := by
  have eq := V19AdaptiveProofTrialLayout.code B M P
    (fun l => V19ScheduleProofPlan.pad (bank B) (out l)) x h len
  funext i
  refine (congrFun eq (Fin.castLEEmb (fit.trans (capacity B)) i)).trans ?_
  change (if h' : i.val < q then out h ⟨i.val,h'⟩ else false) = _
  rw [dite_eq_left i.isLt]

end Placement

variable {Y : Type} {r p c k t q : Y → ℕ} {u : Y → Word} {X : Y → Type}

theorem verdict (P : ∀ i, Plan (X i) (2^p i) (k i)) (test : ∀ i, X i → Bool)
    (input : Fits r u) (R : Computes r u (digits r))
    (L : Computes r u (digits p)) (K : Computes r u (digits k))
    (T : Computes r u (digits t)) (bounds : ∀ i, V19FlowProofPlan.Bounded (P i) (t i))
    (S : Serves r u P t (fun i y => [test i y])) :
    ∃ W : ∀ i, Program (2^p i), Computes r u (digits fun i => (W i).bits) ∧
      Commands r u (fun i => (W i).forward.map rawStep) ∧
      ∀ i, Nonempty (Realization (W i) (controller (P i) (test i)) (t i)) := by
  let A := config r u p k t
  let z : ∀ i, X i → Bits 0 := fun _ _ => zeros 0
  have S' : Serves r u P t (fun i y => test i y :: List.ofFn (z i y)) := by
    simpa only [List.ofFn_zero] using S
  obtain ⟨M,ok⟩ := V19CircuitProofEmit.release (fits A)
    (compute A P test z L K T (number input 0) S')
  obtain ⟨B,F⟩ := generate A M (sizes input R L K T) R
  refine ⟨device A M,B,F,fun i => ⟨?_⟩⟩
  exact realization (setup A i) M (controller (P i) (test i)) (data A P z i)
    (width A i) rfl ⟨fun _ => bounds i⟩ (ready A P test z M ok i)

theorem compile (P : ∀ i, Plan (X i) (2^(p i+c i)) (k i)) (code : ∀ i, X i → Bits (q i))
    (input : Fits r u) (R : Computes r u (digits r))
    (L : Computes r u (digits p)) (C : Computes r u (digits c))
    (K : Computes r u (digits k)) (T : Computes r u (digits t))
    (Q : Computes r u (digits q)) (fit : ∀ i, q i ≤ k i)
    (bounds : ∀ i, V19FlowProofPlan.Bounded (P i) (t i))
    (S : Serves r u P t (fun i y => List.ofFn (code i y))) :
    ∃ D : ∀ i, Device (p i) (q i), Built r u D ∧
      ∀ i {d} [Fintype (X i)] (dim : 2^p i = d) (I : Instrument (X i) d)
        (ok : Exact (port dim (zeros (c i))) (P i) (t i) I),
          Tagged (D i) dim (fine (P i) (port dim (zeros (c i))) (t i) I ok) (code i) := by
  let A := config r u (fun i => p i+c i) k t
  let test : ∀ i, X i → Bool := fun _ _ => true
  have S' : Serves r u P t (fun i y => test i y :: List.ofFn (code i y)) := by
    refine ⟨S.command,?_⟩
    intro Z s v a h D H len
    exact cat D.fit (literal D.fit [true]) (S.output a h D H len)
  have N := plus input L C
  obtain ⟨M,ok⟩ := V19CircuitProofEmit.release (fits A)
    (compute A P test code N K T (number input 0) S')
  have sz := sizes input R N K T
  obtain ⟨B,F⟩ := generate A M sz R
  let b := fun i => base (setup A i) M
  let place := fun i => channel (setup A i) M (fit i)
  have span : ∀ i l, (place i l).val = b i+l.val := fun _ _ => rfl
  have room := fun i => space (setup A i) M (fit i)
  have built := assemble (p := p) (c := c) (device A M) place b span room input L C Q B F
    (offset A M sz)
  refine ⟨_,built,?_⟩
  intro i d inst dim I exactness
  let P' := controller (P i) (test i)
  have size : V19CoherentProofStage.Bounded (setup A i) P' := ⟨fun _ => bounds i⟩
  have ctrl := ready A P test code M ok i
  let H := realization (setup A i) M P' (data A P code i) (width A i) rfl size ctrl
  refine V19AdaptiveProofTrialRecord.record (c i) (device A M i) (place i) (b i) (span i)
    (room i) (P i) H (code i) ?_ dim I exactness
  intro x h len
  dsimp only [H]
  rw [labels]
  exact report (setup A i) M (fit i) P' (fun l => code i ((P i).output l)) x h len

end
end OwfCommit.V19AdaptiveProofTrial
