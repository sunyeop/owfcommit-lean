import V19SlotProofMeasure
import V19SlotProofFinish

/-! Read a coherent estimator into its original classical output space.
The trial slot remains blank, so this run and the joint repair run have
the same initial private register. -/
namespace OwfCommit.V19SlotProofEstimate

open ClassicalInteraction Matrix V19FlowProofPlan V19MotionProof V19GaugeProof
open V19OpeningControlledGate (Word)
open V19SlotProofNested (Tag both both_blank label label_at tape tape_inj layout inner)
open V19SlotProofLayout (Recorded wires)
open V19SlotProofGate (budget)
open V19SlotProofBuild (joint secondRun secondExact)
open V19SlotProofValid (start size live live_blank)
open V19SlotProofSpans (back full_back live_state)
open V19SlotProofCopy (copy clear copied cleared copy_length clear_length)
open V19SlotProofReport (state word short reports)
open V19SlotProofFinish (AcceptBit)
open V19SlotProofMeasure (outcome)
open V19TrialDilation (init)
open InstrumentDilation (Record workspace coordinate)
open V19HeavyWorkspaceSender (Layout)
open scoped Classical

noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {X Y : Type} [Fintype X] [Fintype Y] {p d j k m : ℕ}
    (J : Instrument X d) (E : Instrument Y d) (dim : 2^p = d)
    (t : Tag J j) (u : Tag E k)

theorem acceptBit (accept : Y → Bool) (a : Fin k)
    (h : ∀ y i, u ⟨y,i⟩ a = accept y) : AcceptBit J E u accept a := by
  intro y
  obtain ⟨⟨x,r⟩,rfl⟩ := (coordinate (joint J E)).surjective y
  rw [accepted,V19TrialDilation.readLabel,Equiv.symm_apply_apply]
  change label E u (finProdFinEquiv.symm
    (finProdFinEquiv (x,InstrumentDilation.index E r))).2 _ = _
  rw [Equiv.symm_apply_apply,label_at]
  cases r with
  | none => simp [tape,V19CoherentProofPad.zeros]
  | some z => exact (V19OpeningNativeControl.bits_data true (u z) a).trans (h z.1 z.2)

private theorem act (M : Operator d) :
    extend (workspace J) M * init J = init J * M := by
  ext x j : 1
  obtain ⟨⟨i,t⟩,rfl⟩ := finProdFinEquiv.surjective x
  have h : extend (workspace J) M (finProdFinEquiv (i,t))
      (finProdFinEquiv (j,InstrumentDilation.blank J)) =
      if t = InstrumentDilation.blank J then M i j else 0 :=
    (inner J).extend_entry (inner J) _ _ _ _ _
  simp only [Matrix.mul_apply,V19TrialDilation.init,InstrumentDilation.zeroEmbedding,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [h]
  by_cases e : t = InstrumentDilation.blank J <;> simp [e,ite_mul]

private theorem pull (B : Y → Operator (localDim J)) :
    compress J (ipull (joint J E) B) = ipull E (fun y => compress J (B y)) := by
  rw [← blank_compress,ipull,ipull]
  simp only [Matrix.mul_sum,Matrix.sum_mul]
  refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun i _ => ?_))
  let M := E.kraus y i
  let K := extend (workspace J) M
  change (init J)ᴴ * (Kᴴ * B y * K) * init J = Mᴴ * compress J (B y) * M
  calc
    _ = (K * init J)ᴴ * B y * (K * init J) := by
      simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = _ := by
      rw [show K * init J = init J * M from act J M,← blank_compress]
      simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]

def transfer (p j k : ℕ) := copy (back p j k) ++ clear (back p j k)

theorem small (h : 2*(k+2) ≤ m) : Short m (word (transfer p j k)) :=
  short _ (by omega) (by rw [transfer,List.length_append,copy_length,clear_length]; omega)

theorem transfer_reports :
    Reports (word (transfer p j k)) (both J E dim t u)
      (fun i => live J dim t k (finProdFinEquiv.symm i).1)
      (fun i => label E u (finProdFinEquiv.symm i).2) := by
  apply reports
  intro i
  obtain ⟨⟨x,y⟩,rfl⟩ := finProdFinEquiv.surjective i
  rw [Equiv.symm_apply_apply,transfer,cleared _ _ (state (live J dim t k x)),full_back]
  · intro z
    rw [live_state]
    change Fin.append _ _ (Fin.natAdd _ z) = _
    rw [Fin.append_right]
    rfl
  · intro r off
    rw [live_state]
    unfold state
    rw [layout]
    revert off
    refine Fin.addCases (fun a _ => ?_) (fun a h => ?_) r
    · rw [Fin.append_left,Fin.append_left]
    · exact (h a rfl).elim

variable [Nonempty Y]

def decode (b : Bits (k+2)) : Y := outcome E (Function.invFun (tape E u) b)

theorem decoded (r : Record E) : decode E u (tape E u r) = outcome E r := by
  rw [decode,Function.leftInverse_invFun (tape_inj E u) r]

def readout (p j : ℕ) (h : 2*(k+2) ≤ m) : Run Y (size p j k) m 1 :=
  step (word (transfer p j k)) (small h) (decode E u)

theorem readout_entry (h : 2*(k+2) ≤ m) (B : Y → Operator (size p j k))
    (x y : Fin (localDim J)) (r s : Record E) :
    eval (readout E u p j h).plan 1 [] B
      (both J E dim t u (coordinate (joint J E) (x,r)))
      (both J E dim t u (coordinate (joint J E) (y,s))) =
      if r = s then B (outcome E r) (live J dim t k x) (live J dim t k y) else 0 := by
  have e := report_entry (word (transfer p j k)) (small h) (decode E u)
    (both J E dim t u) _ _ (transfer_reports J E dim t u) B
    (finProdFinEquiv (x,InstrumentDilation.index E r))
    (finProdFinEquiv (y,InstrumentDilation.index E s))
  simp only [Equiv.symm_apply_apply,
    label_at,decoded,(tape_inj E u).eq_iff] at e
  exact e

variable (A : Word (p+k)) (recE : Recorded E dim u A)
    (timeE : budget A (wires p k) ≤ m) (freeE : 2*(k+2) ≤ m)

def program (p j : ℕ) (A : Word (p+k)) (timeE : budget A (wires p k) ≤ m)
    (freeE : 2*(k+2) ≤ m) :=
  V19GaugeProof.seq (secondRun p j k A timeE) (fun _ => readout E u p j freeE)

include recE in
theorem joint_exact (timeE : budget A (wires p k) ≤ m) (freeE : 2*(k+2) ≤ m) :
    Exact (live J dim t k) (program E u p j A timeE freeE).plan 2 (joint J E) :=
  V19SlotProofMeasure.exact (joint J E) (live J dim t k) (both J E dim t u)
    (both_blank J E dim t u) (secondRun p j k A timeE) (readout E u p j freeE)
    (secondExact J E dim t u A recE timeE) (readout_entry J E dim t u freeE)

include J t recE in
theorem exact (timeE : budget A (wires p k) ≤ m) (freeE : 2*(k+2) ≤ m) :
    ∃ P : Run Y (size p j k) m 2, Exact (start dim j k) P.plan 2 E := by
  refine ⟨program E u p j A timeE freeE,?_⟩
  intro B
  rw [V19SlotProofMeasure.restrict J _ _ (live_blank (k := k) J dim t),
    joint_exact J E dim t u A recE timeE freeE B,pull]
  exact congrArg (ipull E) (funext fun y =>
    (V19SlotProofMeasure.restrict J _ _ (live_blank (k := k) J dim t) (B y)).symm)

end
end OwfCommit.V19SlotProofEstimate
