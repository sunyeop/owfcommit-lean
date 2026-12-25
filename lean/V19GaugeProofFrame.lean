import V19GaugeProofSurround

/-! The initialized and selected ranges of a coherent estimate suffice
to describe the entire repair. The unused workspace and Kraus indexing
need never be identified across implementations. -/
namespace OwfCommit.V19GaugeProof

open ClassicalInteraction Matrix V19FlowProofPlan V19MotionProof
open V19ResponderProofLocal (constant eval_constant bind eval_bind eval_map bounded_constant bounded_bind bounded_map)
open V19HeavySourceEstimate V19UniformEstimateRepair RecorderInstrument
open InstrumentComposition
open V19TrialDilation (forward init)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open private OwfCommit.OutputChannel.discardKraus from OutputChannel

variable {d : ℕ} {X : Type} [Fintype X]
    (I : Instrument X d) (accept : X → Bool)

def part (b : Bool) : Matrix (Fin (localDim I)) (Fin d) ℂ :=
  (good I accept).outcome b * init I

theorem part_add : part I accept true + part I accept false = init I := by
  simp [part, Projection.outcome, Matrix.sub_mul]

private theorem part_true :
    (forward I : Operator (localDim I)) * part I accept true =
      V19TrialDilation.projector I accept * InstrumentDilation.embed I := by
  change (forward I : Operator (localDim I)) *
    (((forward I : Operator (localDim I))ᴴ * V19TrialDilation.projector I accept *
      (forward I : Operator (localDim I))) * init I) = _
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    show (forward I : Operator (localDim I)) * (forward I : Operator (localDim I))ᴴ = 1
      from Unitary.coe_mul_star_self (forward I), Matrix.one_mul,
    Matrix.mul_assoc, V19TrialDilation.forward_initialized]

private def row (b : Bool) (o : InstrumentDilation.Record I) : Operator d :=
  match o with
  | none => 0
  | some r => if accept r.1 = b then I.kraus r.1 r.2 else 0

private theorem part_entry (b : Bool) (o : InstrumentDilation.Record I) (i j : Fin d) :
    ((forward I : Operator (localDim I)) * part I accept b)
      (InstrumentDilation.coordinate I (i,o)) j = row I accept b o i j := by
  cases b with
  | true =>
    rw [part_true]
    cases o with
    | none =>
      simp [V19TrialDilation.projector, EdgeDephasing.selectionProjector, Matrix.diagonal_mul, row]
    | some r =>
      cases h : accept r.1 <;> simp [V19TrialDilation.projector, EdgeDephasing.selectionProjector,
        Matrix.diagonal_mul, V19TrialDilation.readLabel, row, h]
  | false =>
    have diff : part I accept false = init I - part I accept true := by
      rw [← part_add, add_sub_cancel_left]
    rw [diff, Matrix.mul_sub, V19TrialDilation.forward_initialized, part_true]
    cases o with
    | none =>
      simp [V19TrialDilation.projector, EdgeDephasing.selectionProjector, Matrix.diagonal_mul, row]
    | some r =>
      cases h : accept r.1 <;> simp [V19TrialDilation.projector, EdgeDephasing.selectionProjector,
        Matrix.diagonal_mul, V19TrialDilation.readLabel, row, h]

private theorem row_eq (b : Bool) (o : InstrumentDilation.Record I) :
    (OutputChannel.discard d (InstrumentDilation.workspace I)).kraus (InstrumentDilation.index I o) *
      ((forward I : Operator (localDim I)) * part I accept b) = row I accept b o := by
  ext i j : 1
  rw [Matrix.mul_apply]
  simp only [OutputChannel.discard, OwfCommit.OutputChannel.discardKraus, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact part_entry I accept b o i j

def exitEffect (M : Operator d) : Operator (localDim I) :=
  (forward I : Operator (localDim I))ᴴ * extend (InstrumentDilation.workspace I) M *
    (forward I : Operator (localDim I))

theorem part_exit (b c : Bool) (M : Operator d) :
    (part I accept b)ᴴ * exitEffect I M * part I accept c =
      ipull I (fun x => if accept x = b ∧ accept x = c then M else 0) := by
  let C := OutputChannel.discard d (InstrumentDilation.workspace I)
  let R (b : Bool) (i : Fin (InstrumentDilation.workspace I)) :=
    C.kraus i * ((forward I : Operator (localDim I)) * part I accept b)
  calc
    _ = ∑ i, (R b i)ᴴ * M * R c i := by
      rw [exitEffect, ← discard_pull]
      simp only [R, C, Matrix.conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
      rfl
    _ = ∑ o, (row I accept b o)ᴴ * M * row I accept c o := by
      rw [← Equiv.sum_comp (InstrumentDilation.index I)]
      simp only [R, C, row_eq]
    _ = _ := by
      rw [Fintype.sum_option, Fintype.sum_sigma]
      simp only [row, Matrix.conjTranspose_zero, Matrix.zero_mul, zero_add, ipull]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : accept x = b <;> by_cases g : accept x = c <;> simp_all

theorem exit_one : exitEffect I (1 : Operator d) = 1 := by
  have ext : extend (InstrumentDilation.workspace I) (1 : Operator d) = 1 :=
    V19HeavyWorkspaceSender.Layout.extend_one (localLayout I)
  rw [exitEffect, ext, Matrix.mul_one]
  exact Unitary.coe_star_mul_self (forward I)

end
end OwfCommit.V19GaugeProof
