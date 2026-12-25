import V19SlotProofAlign

/-! A pair of register-preserving gate programs for an active trial and
a fresh estimate. Both use the same physical allocation. -/
namespace OwfCommit.V19SlotProofBuild

open ClassicalInteraction Matrix SimulatorCost V19FiniteGateSet V19MotionProof
open V19OpeningControlledGate (Word)
open InstrumentDilation (workspace)
open ProverResponseLaw (insert)
open V19SlotProofLayout (slot slot_coord raw Recorded columns blank_test wires_nodup wires)
open V19HeavyWorkspaceSender (Layout instrument)
open V19SlotProofWires (Places extended under on_blank)
open V19SlotProofExtend (wide wide_entry extend_swap)
open V19SlotProofNested (Tag both trial inner outer first second leading cross both_blank)
open V19SlotProofGate (circuit budget word_cost tested)
open V19SlotProofPlan (schedule forward_exact)
open V19TrialDilation (forward init)
open V19WireProof (rename)
open RecorderInstrument (applyGate)
open scoped Classical

noncomputable section
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

variable {X Y : Type} [Fintype X] [Fintype Y] {p d j k m : ℕ}
variable (J : Instrument X d) (E : Instrument Y d) (dim : 2^p = d)
    (t : Tag J j) (u : Tag E k)
    (W : Word (p+j)) (A : Word (p+k))

abbrev joint (J : Instrument X d) (E : Instrument Y d) : Instrument Y (d * workspace J) :=
  instrument (inner J) E
def primary (p j k : ℕ) (W : Word (p+j)) : Word (p+j+2+(k+2)) :=
  rename (leading (p+j+2) k) (circuit W (wires_nodup p j))

def additional (p j k : ℕ) (A : Word (p+k)) : Word (p+j+2+(k+2)) :=
  rename (cross p j k) (circuit A (wires_nodup p k))

theorem primary_cost :
    (primary p j k W).length ≤ budget W (wires p j) := by
  simpa only [primary,rename,List.length_map] using word_cost W (wires_nodup p j)

theorem additional_cost :
    (additional p j k A).length ≤ budget A (wires p k) := by
  simpa only [additional,rename,List.length_map] using word_cost A (wires_nodup p k)

def firstRun (p j k : ℕ) (W : Word (p+j)) (bound : budget W (wires p j) ≤ m) :=
  schedule (primary p j k W) ((primary_cost (p := p) (j := j) (k := k) W).trans bound)

def secondRun (p j k : ℕ) (A : Word (p+k)) (bound : budget A (wires p k) ≤ m) :=
  schedule (additional p j k A) ((additional_cost (p := p) (j := j) (k := k) A).trans bound)

theorem single (recJ : Recorded J dim t W) :
    run (circuit W (wires_nodup p j)) * insert (slot J dim t) =
      insert (slot J dim t) * V19SlotProofUnitary.swap J :=
  V19SlotProofSwap.realize J _ _ W (columns J dim t W recJ)
    _ (tested (wires_nodup p j) (blank_test dim j))

theorem primary_action (recJ : Recorded J dim t W) :
    run (primary p j k W) * insert (both J E dim t u) =
      insert (both J E dim t u) * (under (workspace E) (forward J)).val :=
  extended _ _ _ _ (first J E dim t u) _ _ (single J dim t W recJ)

include E u in
theorem firstExact (recJ : Recorded J dim t W) (bound : budget W (wires p j) ≤ m) :
    Exact (trial J (slot J dim t) k) (firstRun p j k W bound).plan 1 (applyGate (forward J)) := by
  apply forward_exact (primary p j k W) _ _
  have initA : insert (trial J (slot J dim t) k) = insert (both J E dim t u) * InstrumentDilation.zeroEmbedding (d * workspace J) (InstrumentDilation.blank E) := by
    ext x y : 1
    simp [Matrix.mul_apply,InstrumentDilation.zeroEmbedding,ProverResponseLaw.insert,mul_ite,both_blank]
  have preserve : (under (workspace E) (forward J)).val *
      InstrumentDilation.zeroEmbedding (d * workspace J) (InstrumentDilation.blank E) =
      InstrumentDilation.zeroEmbedding (d * workspace J) (InstrumentDilation.blank E) * (forward J).val :=
    on_blank (joint J E) (forward J)
  rw [initA,← Matrix.mul_assoc,primary_action J E dim t u W recJ,Matrix.mul_assoc,
    preserve,Matrix.mul_assoc]

theorem secondExact (recE : Recorded E dim u A) (bound : budget A (wires p k) ≤ m) :
    Exact (both J E dim t u) (secondRun p j k A bound).plan 1 (applyGate (forward (joint J E))) := by
  apply forward_exact (additional p j k A) _ _
  have h := extended _ _ _ _ (second J E dim t u) _ _ (single E dim u A recE)
  rw [extend_swap] at h
  exact h

theorem move (recJ : Recorded J dim t W) (bound : budget W (wires p j) ≤ m) :
    ∃ V : unitaryGroup (Fin (localDim (joint J E))) ℂ,
      (V : Operator (localDim (joint J E))) * init (joint J E) =
        init (joint J E) * (forward J : Operator (localDim J)) ∧
      Exact (both J E dim t u) (firstRun p j k W bound).plan 1 (applyGate V) ∧
      Exact (both J E dim t u) (firstRun p j k W bound).plan 1 (applyGate (star V)) := by
  let V := under (workspace E) (forward J)
  have eq : star V = V := by
    apply Subtype.ext
    change ((outer J E).extend (outer J E) (V19SlotProofUnitary.swap J))ᴴ =
      (outer J E).extend (outer J E) (V19SlotProofUnitary.swap J)
    rw [Layout.extend_adj,V19SlotProofUnitary.adjoint]
  have h : Exact (both J E dim t u) (firstRun p j k W bound).plan 1 (applyGate V) :=
    forward_exact (primary p j k W) _ V (primary_action J E dim t u W recJ)
  exact ⟨V,on_blank (joint J E) (forward J),h,by rw [eq]; exact h⟩

end
end OwfCommit.V19SlotProofBuild
