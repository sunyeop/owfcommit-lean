import V19UniformEstimateRepair
import V19UniformEstimateCutoff

/-! The fixed-seed estimate pair ignores the physical rotation of the
retained workspace bank between the repair and the second estimate. -/
namespace OwfCommit.V19UniformEstimateSpectator

open Matrix ClassicalInteraction NativeSenderOpening ProverInstruments SourceRootReadout
open SourceStopExecution SourceStopExecution.Recorder SourceRepairCost V19HeavySourceRepairLaw
open V19RetainedWorkspace V19HeavyHistoryWorkspace V19HeavyWorkspaceSender V19HeavySlotRotation
open scoped Classical ENNReal
noncomputable section

open private OwfCommit.V19HeavyWorkspaceSender.density_injective from V19HeavyWorkspaceSender
open private OwfCommit.V19RetainedWorkspace.lift from V19RetainedWorkspace
open private OwfCommit.V19HeavySourceEstimate.FixedSeed.afterFirst from V19HeavySourceEstimate
open private OwfCommit.V19PublicModel.Recorder.D from V19PublicModel
open private OwfCommit.V19PublicModel.positive from V19PublicModel
open V19PublicKey

variable {X : Type} [Fintype X] {d : ℕ} (J : Instrument X d) (W r : ℕ) (σ : Equiv.Perm (Fin W))

private abbrev D := dim J W r
private abbrev memory := retainedLayout J W r
private abbrev Spectator := (Fin W → Work J) × Fin r
private abbrev pack := Fintype.equivFin (Register J W r)

private def perm : Equiv.Perm (Spectator J W r) where
  toFun p := (p.1 ∘ σ,p.2)
  invFun p := (p.1 ∘ σ.symm,p.2)
  left_inv := by rintro ⟨s,u⟩; simp [Function.comp_def]
  right_inv := by rintro ⟨s,u⟩; simp [Function.comp_def]

private theorem packed_coordinates (a : Fin d) (s : Spectator J W r) :
    (memory J W r).coordinates.symm (a,Fintype.equivFin _ s) = pack J W r (a,s) := by
  apply (memory J W r).coordinates.injective
  rw [Equiv.apply_symm_apply]
  change _ = (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin (Spectator J W r)))
    ((pack J W r).symm (pack J W r (a,s)))
  rw [Equiv.symm_apply_apply]
  rfl

/-- Trace out the rotated slots by permuting the summation index. This
identity holds for the entire sender marginal, with entangled inputs. -/
theorem reduce_rearrange (ρ : Operator (D J W r)) :
    (memory J W r).reduce (rearrange J W r σ ρ) = (memory J W r).reduce ρ := by
  ext a b : 1
  let tr (M : Operator (D J W r)) (s : Spectator J W r) := M (pack J W r (a,s)) (pack J W r (b,s))
  have reindex (M : Operator (D J W r)) : (memory J W r).reduce M a b = ∑ s, tr M s := by
    unfold Layout.reduce
    rw [← (Fintype.equivFin (Spectator J W r)).sum_comp]
    simp only [packed_coordinates,tr]
  rw [reindex,reindex]
  calc
    _ = ∑ s, tr ρ ((perm J W r σ).symm s) := by
      apply Finset.sum_congr rfl
      intro s _
      exact rearrange_entry J W r σ ρ (a,s) (b,s)
    _ = _ := (perm J W r σ).symm.sum_comp (tr ρ)

theorem reducedState_rotate (ρ : State (D J W r)) :
    (memory J W r).reducedState (Quantum.rotate (rearrangeGate J W r σ) ρ) =
      (memory J W r).reducedState ρ := by
  apply OwfCommit.V19HeavyWorkspaceSender.density_injective
  let U := (rearrangeGate J W r σ : Operator (D J W r))
  change (memory J W r).reduce (U*ρ.density*Uᴴ) = (memory J W r).reduce ρ.density
  exact (congrArg (memory J W r).reduce (rearrangeGate_conj J W r σ ρ.density)).trans
    (reduce_rearrange J W r σ ρ.density)

private theorem repair_branch (K : Instrument Bool (D J W r)) (z : Bool) (ρ : Operator (D J W r)) :
    branchOperator (repairAndShift J W r (rearrangeGate J W r σ) K) z ρ =
      rearrange J W r σ (branchOperator K z ρ) := by
  let U := (rearrangeGate J W r σ : Operator (D J W r))
  rw [← rearrangeGate_conj]
  change (∑ j, (U*K.kraus z j) * ρ * (U*K.kraus z j)ᴴ) =
    U * (∑ j, K.kraus z j * ρ * (K.kraus z j)ᴴ) * Uᴴ
  simp only [Matrix.conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]

theorem repair_law (K : Instrument Bool (D J W r)) (ρ : State (D J W r)) :
    Quantum.law (repairAndShift J W r (rearrangeGate J W r σ) K) ρ = Quantum.law K ρ := by
  ext z
  rw [Quantum.law_apply, Quantum.law_apply, ← branchOperator, ← branchOperator,
    repair_branch, rearrange_trace]

set_option backward.isDefEq.respectTransparency false in
theorem repair_posterior (K : Instrument Bool (D J W r)) (ρ : State (D J W r)) (z : Bool)
    (seen : z ∈ (Quantum.law K ρ).support) :
    (memory J W r).reducedState (Quantum.posterior (repairAndShift J W r (rearrangeGate J W r σ) K) ρ z) =
      (memory J W r).reducedState (Quantum.posterior K ρ z) := by
  let U := repairAndShift J W r (rearrangeGate J W r σ) K
  let L := memory J W r
  let w := (Quantum.law K ρ z).toReal
  have nz : w ≠ 0 := (ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp seen) (PMF.apply_ne_top _ _)).ne'
  have rotated := congrArg L.reduce (Quantum.posterior_weight U ρ z)
  change L.reduce ((Quantum.law U ρ z).toReal • (Quantum.posterior U ρ z).density) =
    L.reduce (branchOperator U z ρ.density) at rotated
  have before := congrArg L.reduce (Quantum.posterior_weight K ρ z)
  change L.reduce (w • (Quantum.posterior K ρ z).density) = L.reduce (branchOperator K z ρ.density) at before
  rw [Layout.reduce_smul] at before
  change L.reduce ((Quantum.law (repairAndShift J W r (rearrangeGate J W r σ) K) ρ z).toReal •
      (Quantum.posterior U ρ z).density) =
    L.reduce (branchOperator (repairAndShift J W r (rearrangeGate J W r σ) K) z ρ.density) at rotated
  rw [Layout.reduce_smul, repair_law, repair_branch, reduce_rearrange, ← before] at rotated
  change w • L.reduce (Quantum.posterior U ρ z).density = w • L.reduce (Quantum.posterior K ρ z).density at rotated
  apply OwfCommit.V19HeavyWorkspaceSender.density_injective
  change L.reduce (Quantum.posterior U ρ z).density = L.reduce (Quantum.posterior K ρ z).density
  simpa only [smul_smul, inv_mul_cancel₀ nz, one_smul] using
    congrArg (fun M : Operator d => w⁻¹ • M) rotated

section Pair

set_option allowUnsafeReducibility true in
attribute [local irreducible] Quantum.law Quantum.posterior

variable {sites padded estimates seeds indices fingerprints : ℕ} {Image : Type}
  (R : Operations sites padded (D J W r) estimates seeds indices fingerprints Image)

/-- Change just the repair posterior by the actual bank permutation. -/
def withShift : Operations sites padded (D J W r) estimates seeds indices fingerprints Image :=
  { R with repair := fun e c g z => repairAndShift J W r (rearrangeGate J W r σ) (R.repair e c g z) }

local notation "R₊" => withShift J W r σ R

theorem fixedSeed_draw (s : Memory (D J W r)) (c : Fin padded) (g : Fin seeds) :
    V19HeavySourceEstimate.FixedSeed.drawSeed R₊ s c g = V19HeavySourceEstimate.FixedSeed.drawSeed R s c g := by
  unfold V19HeavySourceEstimate.FixedSeed.drawSeed
  change (first R s).bind _ = (first R s).bind _
  congr 1
  funext e
  cases e with
  | none => rfl
  | some e =>
    unfold OwfCommit.V19HeavySourceEstimate.FixedSeed.afterFirst
    change (Quantum.law (Quantum.measure (R.read c g)) (R.prepared s.state e)).bind _ =
      (Quantum.law (Quantum.measure (R.read c g)) (R.prepared s.state e)).bind _
    congr 1
    funext z
    exact congrArg (PMF.map (fun ok => some (e,g,z,ok)))
      (repair_law J W r σ (R.repair e c g z) (R.repairedInput s.state e c g z))

private theorem repair_supported {s : Memory (D J W r)} {c : Fin padded} {g : Fin seeds}
    {e : Fin estimates} {h : Fin seeds} {z : Record indices fingerprints} {ok : Bool}
    (seen : some (e,h,z,ok) ∈ (V19HeavySourceEstimate.FixedSeed.drawSeed R s c g).support) :
    ok ∈ (Quantum.law (R.repair e c h z) (R.repairedInput s.state e c h z)).support := by
  unfold V19HeavySourceEstimate.FixedSeed.drawSeed at seen
  obtain ⟨a,_,sampled⟩ := (PMF.mem_support_bind_iff _ _ _).mp seen
  cases a with
  | none => simp [OwfCommit.V19HeavySourceEstimate.FixedSeed.afterFirst] at sampled
  | some a =>
    unfold OwfCommit.V19HeavySourceEstimate.FixedSeed.afterFirst at sampled
    obtain ⟨b,_,read⟩ := (PMF.mem_support_bind_iff _ _ _).mp sampled
    obtain ⟨passed,live,eq⟩ := (PMF.mem_support_map_iff _ _ _).mp read
    have unpacked : a = e ∧ g = h ∧ b = z ∧ passed = ok := by
      simpa only [Option.some.injEq,Prod.mk.injEq] using eq
    obtain ⟨rfl,rfl,rfl,rfl⟩ := unpacked
    exact live

private theorem estimate_after_repair (M : Instrument (Option (Fin estimates)) (D J W r))
    {I : Instrument (Option (Fin estimates)) d} (est : M = instrument (memory J W r) I)
    (K : Instrument Bool (D J W r)) (ρ : State (D J W r)) (z : Bool)
    (seen : z ∈ (Quantum.law K ρ).support) :
    Quantum.law M (Quantum.posterior (repairAndShift J W r (rearrangeGate J W r σ) K) ρ z) =
      Quantum.law M (Quantum.posterior K ρ z) := by
  subst M
  exact (V19HeavyWorkspaceContinuation.law_lift (memory J W r) I _).trans
    ((congrArg (Quantum.law I) (repair_posterior J W r σ K ρ z seen)).trans
      (V19HeavyWorkspaceContinuation.law_lift (memory J W r) I _).symm)

private theorem bind_congr_support {U V : Type} (μ : PMF U) {f g : U → PMF V}
    (same : ∀ u ∈ μ.support, f u = g u) : μ.bind f = μ.bind g := by
  rw [← PMF.bindOnSupport_eq_bind μ f, ← PMF.bindOnSupport_eq_bind μ g]
  apply congrArg (PMF.bindOnSupport μ)
  exact funext fun x => funext (same x)

private theorem pair_congr {m : ℕ}
    (S T : Operations sites padded m estimates seeds indices fingerprints Image)
    (s : Memory m) (c : Fin padded) (g : Fin seeds)
    (sameDraw : V19HeavySourceEstimate.FixedSeed.drawSeed S s c g =
      V19HeavySourceEstimate.FixedSeed.drawSeed T s c g)
    (sameEstimate : ∀ o ∈ (V19HeavySourceEstimate.FixedSeed.drawSeed T s c g).support,
      first S (S.advance s c o) = first T (T.advance s c o)) :
    V19HeavySourceEstimate.FixedSeed.repairedPairSeed S s c g =
      V19HeavySourceEstimate.FixedSeed.repairedPairSeed T s c g := by
  unfold V19HeavySourceEstimate.FixedSeed.repairedPairSeed
  rw [sameDraw]
  apply bind_congr_support
  intro o seen
  rw [sameEstimate o seen]

private theorem dead_first {m : ℕ}
    (S : Operations sites padded m estimates seeds indices fingerprints Image) (s : Memory m)
    (c : Fin padded) (o : Outcome estimates seeds indices fingerprints) (dead : (S.advance s c o).alive = false) :
    first S (S.advance s c o) = PMF.pure none := by
  simp only [first, dead, Bool.false_eq_true, ite_false]

private theorem live_first {m : ℕ}
    (S : Operations sites padded m estimates seeds indices fingerprints Image) (s : Memory m)
    (c : Fin padded) (e : Fin estimates) (g : Fin seeds) (z : Record indices fingerprints) :
    first S (S.advance s c (some (e,g,z,true))) =
      Quantum.law S.estimate (Quantum.posterior (S.repair e c g z) (S.repairedInput s.state e c g z) true) := rfl

private theorem unshifted_input (ρ : State (D J W r)) (e : Fin estimates) (c : Fin padded)
    (g : Fin seeds) (z : Record indices fingerprints) :
    R₊.repairedInput ρ e c g z = R.repairedInput ρ e c g z := rfl

/-- Even the two estimate labels jointly have the same law. The proof uses
only the spectator locality of estimation and keeps every coarse outcome
and repair flag at its original probability. -/
theorem fixedSeed_pair {I : Instrument (Option (Fin estimates)) d}
    (est : R.estimate = instrument (memory J W r) I)
    (s : Memory (D J W r)) (c : Fin padded) (g : Fin seeds) :
    V19HeavySourceEstimate.FixedSeed.repairedPairSeed R₊ s c g =
      V19HeavySourceEstimate.FixedSeed.repairedPairSeed R s c g := by
  refine pair_congr R₊ R s c g (fixedSeed_draw J W r σ R s c g) ?_
  intro o seen
  rcases o with _ | ⟨e,h,z,ok⟩
  · exact (dead_first R₊ s c none rfl).trans (dead_first R s c none rfl).symm
  · cases ok with
    | false =>
      exact (dead_first R₊ s c (some (e,h,z,false)) rfl).trans
        (dead_first R s c (some (e,h,z,false)) rfl).symm
    | true =>
      rw [live_first, live_first, unshifted_input]
      have moved := repair_supported J W r R (s := s) (c := c) (g := g)
        (e := e) (h := h) (z := z) (ok := true) seen
      exact estimate_after_repair J W r σ R.estimate est (R.repair e c h z)
        (R.repairedInput s.state e c h z) true moved

end Pair

section Cyclic

variable [NeZero W] {sites padded estimates seeds indices fingerprints : ℕ} {Image : Type}
  (single : Operations sites padded (d * InstrumentDilation.workspace J) estimates seeds indices fingerprints Image)
  (estimate : Instrument (Option (Fin estimates)) d)

/-- The complete active-slot cycle with its final workspace permutation
omitted. The estimate, measured bin and conditional repair are the real ones. -/
def unshifted : Operations sites padded (D J W r) estimates seeds indices fingerprints Image :=
  { cyclic J W r single estimate with
    repair := fun e c g z => OwfCommit.V19RetainedWorkspace.lift J W r 0 (single.repair e c g z) }

/-- At a fixed seed the cyclic recorder gives the exact same estimate pair
as the experiment with the final bank permutation omitted. -/
theorem cyclic_fixedSeed_pair (s : Memory (D J W r)) (c : Fin padded) (g : Fin seeds) :
    V19HeavySourceEstimate.FixedSeed.repairedPairSeed (cyclic J W r single estimate) s c g =
      V19HeavySourceEstimate.FixedSeed.repairedPairSeed (unshifted J W r single estimate) s c g :=
  fixedSeed_pair J W r (finRotate W) (unshifted J W r single estimate) rfl s c g

end Cyclic

section Native

variable {len : ℕ → ℕ} {F : NativeTargetHash.Family} {K : Index F} {f : FunctionFamily len} {n : ℕ}
  {normal : (V19Grid.schedule K.wire f).normal n = true} {sign : Bool} {k b pairs : ℕ}
  (X : V19OperationalSourceEstimate.Input K f n normal sign k b pairs)

private abbrev A := V19Grid.schedule K.wire f
private abbrev Copy := Fin ((A (K := K) (f := f)).copies.count n)
local notation "Q" => V19OperationalPooledCHV.Native.recorder (V19OperationalSourceEstimate.Input.native X)
local notation "banks" => V19HeavyBankSize.capacity K f n (V19PublicModel.Recorder.T (Q))

private abbrev atPrefix (i : Copy (K := K) (f := f) (n := n)) (t : Transcript) (ctrl : X.circuit.Control) :=
  V19HeavySharedRecorder.instrument K f X.circuit n normal X.factory
    (OwfCommit.V19PublicModel.positive K f normal) X.reflects sign X.blank (Q).W i t ctrl

private abbrev localOps (i : Copy (K := K) (f := f) (n := n)) (t : Transcript) (ctrl : X.circuit.Control) :=
  V19HeavyCyclicOperations.single K f X.circuit n b (padded := (Q).padded)
    (atPrefix X i t ctrl) (X.repair i t ctrl)

/-- The native prefix's source operation with its final bank rotation
omitted. The actual local repair and estimate gate are used unchanged. -/
abbrev beforeRotation (i : Copy (K := K) (f := f) (n := n)) (t : Transcript) (ctrl : X.circuit.Control) :=
  unshifted (atPrefix X i t ctrl) banks X.ref (localOps X i t ctrl) (X.native.estimate i t ctrl)

theorem native_fixedSeed_pair (i : Copy (K := K) (f := f) (n := n)) (t : Transcript) (ctrl : X.circuit.Control)
    (ρ : State (Q).circuit.memory) (c : Fin (Q).padded) (g : Fin (2^V19SourceExtraction.fingerprintBits (len n) b)) :
    V19HeavySourceEstimate.FixedSeed.repairedPairSeed ((Q).ops i t ctrl) ⟨true,ρ⟩ c g =
      V19HeavySourceEstimate.FixedSeed.repairedPairSeed (beforeRotation X i t ctrl) ⟨true,ρ⟩ c g :=
  cyclic_fixedSeed_pair (atPrefix X i t ctrl) banks X.ref (localOps X i t ctrl) (X.native.estimate i t ctrl) _ c g

open V19HeavyInstalledEstimate (rawValue repeatLaw)
open V19PublicRepairSchedule (η δ failure sourceBins nativeCutoff)

local notation "N" => nativeCutoff (Q) k
local notation "copyAt" => V19MarkedDecomposition.componentCopies (A (K := K) (f := f)) n

/-- Two scored-history envelopes and the restore failure from the
two-projector analysis, before applying the numerical cutoff theorem. -/
abbrev repeatEnvelope (prec : ℕ) : ℝ :=
  let t := V19UniformEstimateCutoff.pairs prec+1
  2 * (2 * Real.exp (-(2 * (2 * (t : ℝ)) * (η prec/4)^2))) + (5/8 : ℝ)^t

/-- The analytic CMSZ repeat theorem is applied to the finite two-projector
estimator with the certified number of pairs. For repair, the remaining
tail concerns the actual unrotated physical cycle on reached source rows. -/
theorem sourceTails
    (count : pairs = V19UniformEstimateCutoff.nativePairs (Q) k)
    (repeat_bound : ∀ (G : V19PhysicalReadout.Dilation X.circuit.memory) (ρ : State X.circuit.memory),
      eventProb (repeatLaw (V19HeavySourceEstimate.estimator G (V19UniformEstimateCutoff.nativePairs (Q) k)) ρ)
        (fun a => η N/2 < |rawValue (V19UniformEstimateCutoff.nativePairs (Q) k) a.1 -
          rawValue (V19UniformEstimateCutoff.nativePairs (Q) k) a.2|) ≤ repeatEnvelope N)
    (repair_bound : ∀ c j (p : V19PrivateStopping.Row (OwfCommit.V19PublicModel.Recorder.D (Q) c)),
      some p ∈ (V19HeavyCapturedCut.before K f (Q).circuit n normal (Q).ops
        (Q).initial (Q).base c (copyAt c j) (W := (Q).W)).support →
      ∀ (ρ : State (Q).circuit.memory) (slot : Fin (Q).padded)
        (seed : Fin (2^V19SourceExtraction.fingerprintBits (len n) b)),
      eventProb (V19HeavySourceEstimate.FixedSeed.repairedPairSeed
        (beforeRotation X (copyAt c j) p.transcript p.control) ⟨true,ρ⟩ slot seed)
        (fun a => η N < |rawValue pairs a.1-rawValue pairs a.2|) ≤ failure (sourceBins (Q)) N) : X.SourceTails := by
  constructor
  · intro i t ctrl ρ
    let G := V19HeavySourceEstimate.Native.sourceGuessDilation K f X.circuit n normal
      (V19HeavyInstalledEstimate.component K f n i) i sign t ctrl
    change eventProb (repeatLaw (V19HeavySourceEstimate.estimator G pairs) ρ)
      (fun a => η N/2 < |rawValue pairs a.1-rawValue pairs a.2|) ≤ δ N
    let L := V19UniformEstimateCutoff.nativePairs (Q) k
    have same (v : ℕ) (eq : v = L) :
        eventProb (repeatLaw (V19HeavySourceEstimate.estimator G v) ρ)
          (fun a => η N/2 < |rawValue v a.1-rawValue v a.2|) ≤ δ N := by
      subst v
      exact (repeat_bound G ρ).trans (V19UniformEstimateCutoff.total N
        (V19UniformEstimateCutoff.native_positive (Q) k))
    exact same pairs count
  · intro c j p reached ρ slot seed
    rw [native_fixedSeed_pair X (copyAt c j) p.transcript p.control ρ slot seed]
    exact repair_bound c j p reached ρ slot seed

end Native
end
end OwfCommit.V19UniformEstimateSpectator
