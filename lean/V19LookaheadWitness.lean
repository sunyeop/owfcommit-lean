import V19SampledWitness
import V19NativeCoverage

/-! A source lookahead stopped at a uniformly chosen root iteration. The
accepted word and source witnesses are read from the same terminal outcome. -/
namespace OwfCommit.V19LookaheadWitness

open ClassicalInteraction ProverInstruments RecorderInstrument RecorderMarginals RecordingCoverage
open RecorderFirstOccurrence SourceRootReadout SourceStopExecution V19RecorderInstrument
open NativeSenderOpening TwoPhaseCommitment V19PrivateStopping V19PublicKey V19OrderedArrival
open scoped Classical ENNReal
noncomputable section

section Count
variable {Ω E Y : Type} [Fintype Ω] [Fintype E] [Fintype Y] {d : ℕ}
  (P : Plan Ω E Y d) (W : ℕ) [NeZero W] (ρ : State d)

omit [NeZero W] in
private theorem slot_mass (ω : Ω) (j : Fin W) (B : JointOperator d 1) (event : Option Y → Prop) :
    eventMass (P.lookaheadAt ω j.val) B (fun z => event z.2.2) =
      eventMass (P.runCycles ω W) B (fun h => event (historyTrial W h j)) := by
  rw [eventMass_scoreMass,eventMass_scoreMass,← joint_prefix_score P ω W j]
  simp only [atPrefixRecord_here,historyTrial]
  rfl

theorem stopped_word_event (event : Option Y → Prop) :
    (((V19OrderedMissing.stoppedWithFresh P W ρ).map fun z => decide (event z.2)) true).toReal =
      uniformStopMass (fun z : Σ _ : Ω, History E Y W =>
        ((P.virtual W).branch z (unitReference ρ.density)).trace.re)
        (fun z j => event (historyTrial W z.2 j)) := by
  let B := unitReference ρ.density
  have same := V19OrderedMissing.test_weight P W ρ (fun _ a => event a)
  refine same.trans ?_
  change _ = uniformStopMass (fun z => ((P.virtual W).branch z B).trace.re) _
  have slots : (∑ z : StoppedOutcome Ω E Y W, ∑ a : Option Y, if event a then
      ((P.trial z.1).branch a ((P.liveStopped W).branch z B)).trace.re else 0) =
      (∑ j : Fin W, ∑ ω : Ω, eventMass (P.lookaheadAt ω j.val) (P.root.branch ω B) (fun z => event z.2.2)) / W := by
    simp only [Fintype.sum_sigma,Fintype.sum_prod_type,eventMass,Finset.sum_div]
    rw [Finset.sum_comm (s := (Finset.univ : Finset Ω)) (t := (Finset.univ : Finset (Fin W)))]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ω _ =>
      Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => ?_
    rw [← P.liveProbe_after_stop, P.liveProbe_branch_eq_lookahead, P.lookahead_branch]
    by_cases ok : event a <;> simp [ok,Matrix.trace_smul,Complex.real_smul,div_eq_mul_inv,mul_comm]
    left
    field_simp
  rw [slots]
  simp_rw [slot_mass P W]
  simp only [eventMass,uniformStopMass,Fintype.sum_sigma,P.virtual_branch]
end Count

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  {C : Circuit} (D : Recording C) (R : PublicStop.Rule) (n : ℕ)
private abbrev A := V19Grid.schedule I.wire f
private abbrev Y := Bits (F.width n)
variable (i : Fin ((A I f).copies.count n)) (normal : (A I f).normal n = true)
  (L : V19InstrumentReflection.Implementation C) (negate : Bool) (positive : 1 ≤ n)
  {Ω E : Type} [Fintype Ω] [Fintype E] (W : ℕ) [NeZero W]
  (plan : Plan Ω E (Y (F := F) n) C.memory)
  (t : Transcript) (mask : Message) (c : C.Control) (memory : D.Memory) (ρ : State C.memory)

private abbrev Stop := StoppedOutcome Ω E (Y (F := F) n) W × State C.memory

/-- The stopped recorder returns its private history and exact posterior.
The fresh reflection on that posterior keeps the measured witness coordinate. -/
def experiment : PMF (Stop (Ω := Ω) (E := E) (F := F) (C := C) n W × Option (V19SampledWitness.Report C (F.width n))) :=
  (measured (plan.liveStopped W) ρ).bind fun z =>
    (V19SampledWitness.sample I f R n i normal L negate positive D ⟨t,⟨mask,c,z.2,memory⟩⟩).map (fun o => (z,o))

theorem successful {z} {q : V19SampledWitness.Report C (F.width n)}
    (live : (z,some q) ∈ (experiment I f D R n i normal L negate positive W plan t mask c memory ρ).support) :
    V19SampledWitness.Valid I f C R n i positive q := by
  obtain ⟨_,_,next⟩ := (PMF.mem_support_bind_iff _ _ _).mp live
  obtain ⟨report,found,same⟩ := (PMF.mem_support_map_iff _ _ _).mp next
  obtain ⟨_,rfl⟩ := Prod.mk.inj same
  exact V19SampledWitness.sample_valid I f R n i normal L negate positive D _ found

variable (idle : ∀ p : V19PrivateStopping.Row D, emit D (V19BranchExecution.answerAt (A I f) n i) p =
    ((C.send (V19BranchExecution.answerAt (A I f) n i) p.transcript p.control).run p.state).map
      (Option.map fun (a,c,s) => ⟨a,c,s,p.memory⟩))
  (uses : ∀ z ∈ (measured (plan.liveStopped W) ρ).support,
    Quantum.law (plan.trial z.1.1) z.2 = Quantum.law
      (V19PrivateRootTrial.instrument I f C R n i normal L negate positive t mask c) z.2)

include idle uses in
theorem word_marginal :
    (experiment I f D R n i normal L negate positive W plan t mask c memory ρ).map
      (fun z => (z.1,z.2.map V19SampledWitness.Report.word)) = V19OrderedMissing.stoppedWithFresh plan W ρ := by
  rw [experiment,PMF.map_bind,V19OrderedMissing.stoppedWithFresh]
  rw [← PMF.bindOnSupport_eq_bind,← PMF.bindOnSupport_eq_bind]
  congr 1
  funext z reached
  rw [PMF.map_comp,uses z reached,← V19SampledWitness.sample_word I f R n i normal L negate positive
    D ⟨t,⟨mask,c,z.2,memory⟩⟩ idle,PMF.map_comp]
  rfl

include idle uses in
/-- The actual probability of reading a witness whose word lies outside the
fixed candidate set is exactly its virtual, uniform-iteration probability. -/
theorem outside_eq (S : Finset (Y (F := F) n)) :
    (((experiment I f D R n i normal L negate positive W plan t mask c memory ρ).map
      (fun z => decide (∃ q, z.2 = some q ∧ q.word ∉ S))) true).toReal =
      V19NativeCoverage.outside plan W ρ S := by
  let event := fun w : Option (Y (F := F) n) => ∃ a, w = some a ∧ a ∉ S
  have eq := stopped_word_event plan W ρ event
  rw [← word_marginal I f D R n i normal L negate positive W plan t mask c memory ρ idle uses,PMF.map_comp] at eq
  refine Eq.trans ?_ eq
  congr 3
  funext z
  rcases z with ⟨h,_ | w⟩ <;> simp [event]

end
end OwfCommit.V19LookaheadWitness
