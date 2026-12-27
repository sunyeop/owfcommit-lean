import OwfCommit.Recording.Coverage.ResampledTrial
import OwfCommit.Recording.Estimates.TrialDilation

/-! A native word trial samples a new key and future receiver coins on each
call and runs on the sender state left by the actual emitted mask. -/
namespace OwfCommit.PrivateRootTrial

open CompilerTarget ClassicalInteraction ProverInstruments SourceStopExecution NativeSenderOpening TwoPhaseCommitment
open InstrumentComposition SourceRootReadout PublicHashKey PrivateStopping RecordedRun
open ResampledTrial TrialDilation
open scoped Classical ENNReal ComplexOrder
noncomputable section

section Laws

variable {d : ℕ} {Y Z : Type} [Fintype Y] [Fintype Z]

private theorem law_weight (J : Instrument Y d) (s : State d) (y : Y) :
    (Quantum.law J s y).toReal = (branchOperator J y s.density).trace.re := by
  have pos : (branchOperator J y s.density).PosSemidef :=
    Matrix.posSemidef_sum _ fun j _ => s.positive.mul_mul_conjTranspose_same (J.kraus y j)
  rw [Quantum.law_apply]
  exact ENNReal.toReal_ofReal (Complex.nonneg_iff.mp pos.trace_nonneg).1

theorem law_effect (J : Instrument Y d) (s : State d) (y : Y) :
    (Quantum.law J s y).toReal = OpeningHybrid.born (effect J y) s.density := by
  rw [law_weight]
  unfold branchOperator effect OpeningHybrid.born
  simp only [Matrix.sum_mul,Matrix.trace_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg Complex.re (Matrix.trace_mul_cycle _ _ _)

private theorem trace_ref (B : Operator d) : (unitReference B).trace = B.trace := by
  simp [unitReference,Matrix.trace,Matrix.diag,Fintype.sum_prod_type]

theorem law_mix (μ : PMF Z) (J : Z → Instrument Y d) (s : State d) :
    Quantum.law (mix μ J) s = μ.bind (fun z => Quantum.law (J z) s) := by
  ext y
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [law_weight, ← trace_ref, ← unitReference_branch,mix_branch,Matrix.trace_sum,Complex.re_sum,
    PMF.bind_apply,tsum_fintype,ENNReal.toReal_sum (fun z _ => ENNReal.mul_ne_top (μ.apply_ne_top _) (PMF.apply_ne_top _ _))]
  apply Finset.sum_congr rfl
  intro z _
  rw [ENNReal.toReal_mul,law_weight,unitReference_branch,Matrix.trace_smul,trace_ref]
  exact Complex.re_ofReal_mul _ _

end Laws

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (R : PublicStop.Rule) (n : ℕ)
private abbrev A := ProtocolGrid.schedule I.wire f
variable (i : Fin ((A I f).copies.count n)) (normal : (A I f).normal n = true)
  (L : InstrumentReflection.Implementation C) (negate : Bool) (positive : 1 ≤ n)

abbrev Word := Option (Bits (F.width n))

/-- A mixed instrument immediately after the mask. It only uses information
available there, together with new receiver coins. The private list is absent
from its input and its returned word is unfiltered. -/
def instrument (t : Transcript) (mask : Message) (c : C.Control) : Instrument (Word (F := F) n) C.memory :=
  letI : Fintype (Index.Keys F n) := I.finiteKeys n
  mix (Index.keys F n) fun key =>
    mix (PMF.uniformOfFintype (SecondTape I f n i normal)) fun second =>
      mix (PMF.uniformOfFintype (LaterTape I f n i)) fun later =>
        nativePostMask I f C R n i L negate positive (keyTape I f n i normal key second later) t mask c

theorem instrument_law (t : Transcript) (mask : Message) (c : C.Control) (s : State C.memory) :
    Quantum.law (instrument I f C R n i normal L negate positive t mask c) s =
      (Index.keys F n).bind fun key =>
      (PMF.uniformOfFintype (SecondTape I f n i normal)).bind fun second =>
      (PMF.uniformOfFintype (LaterTape I f n i)).bind fun later =>
        Quantum.law (nativePostMask I f C R n i L negate positive (keyTape I f n i normal key second later) t mask c) s := by
  let _ : Fintype (Index.Keys F n) := I.finiteKeys n
  let row := fun key second later => nativePostMask I f C R n i L negate positive
    (keyTape I f n i normal key second later) t mask c
  let a := PMF.uniformOfFintype (SecondTape I f n i normal)
  let b := PMF.uniformOfFintype (LaterTape I f n i)
  let outer := fun key => mix a fun second => mix b (row key second)
  have first := law_mix (Index.keys F n) outer s
  apply first.trans
  apply congrArg (PMF.bind (Index.keys F n))
  funext key
  apply (law_mix a (fun second => mix b (row key second)) s).trans
  apply congrArg (PMF.bind a)
  funext second
  exact law_mix b (row key second) s

variable {C} (D : Recording C) {W : ℕ} (slots : D.Memory → Fin ((A I f).copies.count n) → Slots F n W)

def recorded : Option (OrderedArrival.Saved D) → PMF (Word (F := F) n)
  | none => PMF.pure none
  | some m => (Quantum.law (instrument I f C R n i normal L negate positive m.transcript m.emission.digest
      m.emission.control) m.emission.state).map (Option.filter fun w => decide (w ∉ RecordedSecond.savedWords n (slots m.emission.memory i)))

private abbrev digest := BranchExecution.answerAt (A I f) n i
variable (idle : ∀ p : Row D, emit D (digest I f n i) p =
  ((C.send (digest I f n i) p.transcript p.control).run p.state).map
    (Option.map fun (a,c,s) => ⟨a,c,s,p.memory⟩))

include idle in
theorem fixed_law (m : OrderedArrival.Saved D) (tape : KeyInjection.Tape (A I f) n) :
    Quantum.law (nativePostMask I f C R n i L negate positive tape m.transcript m.emission.digest m.emission.control)
      m.emission.state = nativeWordLaw I f C R n i L negate positive tape m := by
  ext word
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [law_effect,native_postMask_atom I f C R n i L negate positive tape m idle]

include idle in
theorem trial_eq (m : Option (OrderedArrival.Saved D)) :
    trial I f D R n i normal slots L negate positive m =
      recorded I f R n i normal L negate positive D slots m := by
  cases m with
  | none => simp [trial,trialAtKey_abort,recorded,PMF.bind_const]
  | some m =>
    simp only [trial,trialAtKey,recorded,instrument_law,PMF.map_bind]
    apply congrArg (PMF.bind (Index.keys F n))
    funext key
    apply congrArg (PMF.bind (PMF.uniformOfFintype (SecondTape I f n i normal)))
    funext second
    apply congrArg (PMF.bind (PMF.uniformOfFintype (LaterTape I f n i)))
    funext later
    rw [fixed_law I f R n i L negate positive D idle m]
    unfold nativeWordLaw OrderedFresh.physicalRead
    rw [PMF.map_bind]
    rfl

include idle in
/-- The physical forced-word experiment is the actual mask and posterior
followed by one call to the list-independent private instrument. -/
theorem experiment_eq (choose : Predicate D (A I f) n) (active : Active (A I f) n) :
    OrderedFresh.experiment I f D R n i choose active slots L negate positive =
      (capture I f D R n i normal choose active).bind (recorded I f R n i normal L negate positive D slots) := by
  rw [ResampledTrial.experiment I f D R n i normal slots L negate positive choose active]
  exact congrArg _ (funext (trial_eq I f R n i normal L negate positive D slots idle))

end
end OwfCommit.PrivateRootTrial
