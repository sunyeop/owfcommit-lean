import OwfCommit.Recording.Roots.CommonRootReadout
import OwfCommit.Recording.Estimates.UniformEstimateActiveCMSZ

/-! Value estimation can use the original sender's finite instrument and
carry the root bank as an untouched spectator. The native score transports
to that instrument independently of a completion of the larger dilation. -/
namespace OwfCommit.RootEstimatorSector

open Matrix ClassicalInteraction NativeSenderOpening ProverInstruments SourceRootReadout
open SourceStopExecution SourceStopExecution.Recorder SourceRepairCost HeavySourceRepairLaw
open HeavyWorkspaceSender RetainedWorkspace HeavyHistoryWorkspace PublicHashKey
open HeavySourceEstimate.Native CompilerTarget
open scoped Classical ENNReal MatrixOrder ComplexOrder
noncomputable section

open private OwfCommit.GuessEffect.positive_of_born from OwfCommit.Binding.GuessEffect
open private OwfCommit.HeavyInstalledEstimate.terminal_lift from OwfCommit.Recording.HeavySources.InstalledEstimate
open private OwfCommit.CommonRootReachBanks.slotBlank from OwfCommit.Recording.Roots.CommonRootReachBanks

section Effects

private theorem born_extend {d w : ℕ} (L : Layout d w) (E : Operator d) (ρ : State L.dim) :
    OpeningHybrid.born (L.extend L E) ρ.density = OpeningHybrid.born E (L.reducedState ρ).density := by
  unfold OpeningHybrid.born
  change ((L.extend L E) * ρ.density).trace.re = (E * L.reduce ρ.density).trace.re
  rw [← L.reduce_trace ((L.extend L E) * ρ.density), Layout.reduce_left_mul]

private theorem born_unique {d : ℕ} {A B : Operator d} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (same : ∀ ρ : State d, OpeningHybrid.born A ρ.density = OpeningHybrid.born B ρ.density) : A = B := by
  apply le_antisymm
  · apply sub_nonneg.mp
    refine (OwfCommit.GuessEffect.positive_of_born _ (hb.sub ha) fun ρ => ?_).nonneg
    have scores := same ρ
    change (A * ρ.density).trace.re = (B * ρ.density).trace.re at scores
    simp only [OpeningHybrid.born, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, scores, sub_self, le_refl]
  · apply sub_nonneg.mp
    refine (OwfCommit.GuessEffect.positive_of_born _ (ha.sub hb) fun ρ => ?_).nonneg
    have scores := same ρ
    change (A * ρ.density).trace.re = (B * ρ.density).trace.re at scores
    simp only [OpeningHybrid.born, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, scores, sub_self, le_refl]

end Effects

section Native

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ) (normal : (ProtocolGrid.schedule I.wire f).normal n = true) (sign : Bool)
  {X : Type} [Fintype X] (J : Instrument X C.memory) (slots ref : ℕ) (reference : Fin ref)

private abbrev grid := ProtocolGrid.schedule I.wire f
private abbrev Copy := Fin ((grid I f).copies.count n)
local notation "M" => retainedLayout J slots ref
local notation "O" => Layout.product C.output (retainedCount J slots ref)
local notation "bankBlank" => retainedBlank J slots ref reference
local notation "C₁" => HeavyWorkspaceSender.retainedCircuit C J slots ref reference

variable (i : Copy I f n) (t : Transcript) (ctrl : C.Control)
local notation "comp" => HeavyInstalledEstimate.component I f n i

/-- The physical source continuation on the retained sender has the same
effect as the original continuation extended by the identity on the bank. -/
theorem source_effect : sourceGuessEffect I f C₁ n normal comp i sign t ctrl =
    (M).extend (M) (sourceGuessEffect I f C n normal comp i sign t ctrl) := by
  let E := sourceGuessEffect I f C n normal comp i sign t ctrl
  have herm : ((M).extend (M) E).IsHermitian := by
    change ((M).extend (M) E)ᴴ = (M).extend (M) E
    rw [Layout.extend_adj, (sourceGuessEffect_pos I f C n normal comp i sign t ctrl).1.eq]
  refine born_unique (sourceGuessEffect_pos I f C₁ n normal comp i sign t ctrl).1 herm ?_
  intro ρ
  calc
    _ = probability (nativeTest I f C₁ n normal comp i sign t ctrl ρ) :=
      (sourceGuessEffect_atom I f C₁ n normal comp i sign t ctrl ρ).symm
    _ = probability (nativeTest I f C n normal comp i sign t ctrl ((M).reducedState ρ)) :=
      congrArg probability (HeavyInstalledEstimate.NativeTransport.nativeTest_reduce C (M) (O) bankBlank n I f
        normal comp i sign t ctrl ρ)
    _ = OpeningHybrid.born E ((M).reducedState ρ).density :=
      sourceGuessEffect_atom I f C n normal comp i sign t ctrl ((M).reducedState ρ)
    _ = _ := (born_extend (M) E ρ).symm

/-- Compression of the installed large dilation agrees with the lifted
small effect. This statement concerns the initialized test only. -/
theorem compression :
    let G := sourceGuessDilation I f C₁ n normal comp i sign t ctrl
    G.initᴴ * G.accept * G.init = (M).extend (M) (sourceGuessEffect I f C n normal comp i sign t ctrl) :=
  (sourceGuessDilation_compression I f C₁ n normal comp i sign t ctrl).trans
    (source_effect I f C n normal sign J slots ref reference i t ctrl)

variable (pairs : ℕ)
local notation "E₀" => HeavyInstalledEstimate.estimateAt I f C n normal sign pairs i t ctrl

/-- A sector-preserving physical estimator. Lift the complete finite
instrument, so this choice fixes the post-estimate state as well. -/
def estimateAt : Instrument (Label (2*(pairs+1)+1)) (dim J slots ref) := instrument (M) E₀

local notation "E₁" => estimateAt I f C n normal sign J slots ref i t ctrl pairs

theorem estimate_law (ρ : State (dim J slots ref)) :
    Quantum.law E₁ ρ = Quantum.law E₀ ((M).reducedState ρ) :=
  HeavyWorkspaceContinuation.law_lift (M) E₀ ρ

theorem estimate_posterior (ρ : State (dim J slots ref)) (e : Label (2*(pairs+1)+1))
    (seen : e ∈ (Quantum.law E₁ ρ).support) :
    (M).reducedState (Quantum.posterior E₁ ρ e) = Quantum.posterior E₀ ((M).reducedState ρ) e :=
  HeavyWorkspaceContinuation.posterior_lift (M) E₀ ρ e seen

/-- The mean on the installed retained sender is still the actual native
continuation score, evaluated before any source recording. -/
theorem unbiased (ρ : State (dim J slots ref)) :
    expectation (Quantum.law E₁ ρ) (HeavySourceEstimate.value pairs) = CompilerTarget.probability
      (nativeTest I f C₁ n normal comp i sign t ctrl ρ) := by
  rw [estimate_law]
  calc
    _ = CompilerTarget.probability (nativeTest I f C n normal comp i sign t ctrl ((M).reducedState ρ)) :=
      sourceEstimate_unbiased I f C n normal comp i sign t ctrl pairs ((M).reducedState ρ)
    _ = _ := (congrArg CompilerTarget.probability
      (HeavyInstalledEstimate.NativeTransport.nativeTest_reduce C (M) (O) bankBlank n I f
        normal comp i sign t ctrl ρ)).symm

/-- No Kraus branch of the selected estimator changes any root-slot
basis value. This is stronger than equality of its label probabilities. -/
theorem estimate_carries (j : Fin slots) (e : Label (2*(pairs+1)+1)) (k : Fin ((E₁).rank e)) :
    Carries J slots ref j j ((E₁).kraus e k) :=
  onData_carries J slots ref j ((E₀).kraus e k)

theorem posterior_blank (j : Fin slots) (e : Label (2*(pairs+1)+1)) (ρ : State (dim J slots ref))
    (blank : BlankAt J slots ref j ρ.density) (seen : e ∈ (Quantum.law E₁ ρ).support) :
    BlankAt J slots ref j (Quantum.posterior E₁ ρ e).density :=
  HeavyHistoryWorkspace.posterior_blank J slots ref E₁ e
    (estimate_carries I f C n normal sign J slots ref i t ctrl pairs j e) ρ blank seen

variable {sites padded seeds indices fingerprints : ℕ} {Image : Type}
  (R : Operations sites padded (dim J slots ref) (2*(pairs+1)+1) seeds indices fingerprints Image)

/-- Transfer the complete pair of estimates, rather than its two marginal
laws, to the finite scorer on the original sender. -/
theorem repeat_law (installed : R.estimate = E₁) (ρ : State (dim J slots ref)) :
    terminalPair R ⟨true,ρ⟩ = HeavyInstalledEstimate.repeatLaw E₀ ((M).reducedState ρ) := by
  apply OwfCommit.HeavyInstalledEstimate.terminal_lift (M) E₀ R installed ρ
  exact HeavySourceEstimate.estimator_total _ _ _

/-- The source budget uses the original fair-guess score at a terminated
controller and the same actual native test at a live controller. -/
theorem installed_unbiased (installed : R.estimate = E₁) (s : Memory (dim J slots ref)) :
    expectation (first R s) (HeavySourceEstimate.value pairs) = probability
      (fairScore (nativeTest I f C₁ n normal comp i sign t ctrl) s) := by
  cases live : s.alive with
  | false =>
    simp only [first, fairScore, live, Bool.false_eq_true, ite_false, expectation_pure, HeavySourceEstimate.value]
    norm_num [CompilerTarget.probability, PMF.uniformOfFintype_apply]
  | true =>
    simp only [first, fairScore, live, ite_true, installed]
    exact unbiased I f C n normal sign J slots ref reference i t ctrl pairs s.state

open CommonRootReachSource CommonRootReachBanks

private theorem carries_noLeak (j : Fin slots) (K : Operator (dim J slots ref)) (same : Carries J slots ref j j K) :
    NoLeak (OwfCommit.CommonRootReachBanks.slotBlank J slots ref j) K := by
  let pack := Fintype.equivFin (Register J slots ref)
  intro a b outside inside
  obtain ⟨a,rfl⟩ := pack.surjective a
  obtain ⟨b,rfl⟩ := pack.surjective b
  have left : a.2.1 j ≠ InstrumentDilation.blank J := by
    simpa only [OwfCommit.CommonRootReachBanks.slotBlank, pack, Equiv.symm_apply_apply] using outside
  have right : b.2.1 j = InstrumentDilation.blank J := by
    simpa only [OwfCommit.CommonRootReachBanks.slotBlank, pack, Equiv.symm_apply_apply] using inside
  exact same a b (by rwa [right])

private theorem extend_noLeak {m w : ℕ} (extra : Layout m w) {inside : Fin m → Prop} {K : Operator m}
    (good : NoLeak inside K) : NoLeak (fun a => inside (extra.coordinates a).1) (extra.extend extra K) := by
  intro a b outside insideB
  obtain ⟨⟨a,u⟩,rfl⟩ := extra.coordinates.symm.surjective a
  obtain ⟨⟨b,v⟩,rfl⟩ := extra.coordinates.symm.surjective b
  simp only [Equiv.apply_symm_apply] at outside insideB
  rw [Layout.extend_entry, good a b outside insideB]
  split <;> rfl

variable {Y : Type} [Fintype Y] (S : Instrument Y (dim J slots ref)) (sourceSlots sourceRef : ℕ)

/-- The estimate field required by the actual nested source recorder's
sector invariant. The outer bank and inner root slots may be entangled. -/
theorem outer_estimate_noLeak (j : Fin slots) (e : Label (2*(pairs+1)+1))
    (k : Fin ((liftEstimate S sourceSlots sourceRef E₁).rank e)) :
    NoLeak (innerSector J slots ref S sourceSlots sourceRef j)
      ((liftEstimate S sourceSlots sourceRef E₁).kraus e k) := by
  let extra := retainedLayout S sourceSlots sourceRef
  have preserved := carries_noLeak C J slots ref j _ (estimate_carries I f C n normal sign J slots ref i t ctrl pairs j e k)
  exact extend_noLeak extra preserved

variable [NeZero sourceSlots]
  (single : Operations sites padded ((dim J slots ref) * InstrumentDilation.workspace S)
    (2*(pairs+1)+1) seeds indices fingerprints Image)

/-- The actual continuing source operation built from the replacement
estimate meets the estimate half of the nested root-sector condition. -/
theorem cyclic_estimate_noLeak (j : Fin slots) (e : Label (2*(pairs+1)+1))
    (k : Fin ((cyclic S sourceSlots sourceRef single E₁).estimate.rank e)) :
    NoLeak (innerSector J slots ref S sourceSlots sourceRef j)
      ((cyclic S sourceSlots sourceRef single E₁).estimate.kraus e k) :=
  outer_estimate_noLeak I f C n normal sign J slots ref i t ctrl pairs S sourceSlots sourceRef j e k

end Native
end
end OwfCommit.RootEstimatorSector
