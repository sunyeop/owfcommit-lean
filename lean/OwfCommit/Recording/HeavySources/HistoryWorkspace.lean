import OwfCommit.Recording.HeavySources.SlotRotation
import OwfCommit.Recording.Coverage.SourceCapture
import OwfCommit.Recording.RecorderLinearReplay
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! In the continuing source recorder, each reached repair releases the
active slot by advancing the retained workspace. The next unused slot
is still blank at the actual stopping estimate. -/
namespace OwfCommit.HeavyHistoryWorkspace

open Matrix ClassicalInteraction ProverInstruments SourceRootReadout SourceStopExecution
open SourceStopExecution.Recorder RetainedWorkspace
open scoped Classical ENNReal Kronecker
noncomputable section

variable {X : Type} [Fintype X] {d : ℕ} (J : Instrument X d) (W r : ℕ)
private abbrev D := dim J W r
private abbrev pack := Fintype.equivFin (Register J W r)

/-- The matrix can move a workspace register, but each nonzero entry
copies its exact basis value from `old` to `next`. -/
def Carries (old next : Fin W) (K : Operator (D J W r)) : Prop :=
  ∀ a b : Register J W r, a.2.1 next ≠ b.2.1 old → K (pack J W r a) (pack J W r b) = 0

theorem carries_adj {a b : Fin W} {K : Operator (D J W r)} (copy : Carries J W r a b K) :
    Carries J W r b a Kᴴ := by
  intro u v ne
  rw [Matrix.conjTranspose_apply,copy v u (Ne.symm ne),star_zero]

theorem carries_mul {a b c : Fin W} {K L : Operator (D J W r)}
    (later : Carries J W r b c K) (earlier : Carries J W r a b L) : Carries J W r a c (K*L) := by
  intro u v ne
  rw [Matrix.mul_apply,← (pack J W r).sum_comp]
  apply Finset.sum_eq_zero
  intro x _
  by_cases same : u.2.1 c = x.2.1 b
  · rw [earlier x v (by simpa only [same] using ne),mul_zero]
  · rw [later u x same,zero_mul]

theorem onSlot_carries {active j : Fin W} (other : j ≠ active)
    (K : Operator (d * InstrumentDilation.workspace J)) :
    Carries J W r j j (onSlot J W r active K) := by
  intro a b ne
  have splitNe : (split J W r active a).2 ≠ (split J W r active b).2 :=
    fun eq => ne (congrArg (fun s : Spectator J W r active => s.1 ⟨j,other⟩) eq)
  rw [onSlot_entry,ite_eq_right splitNe]

theorem conjugate_blank {a b : Fin W} {K : Operator (D J W r)} (copy : Carries J W r a b K)
    (ρ : Operator (D J W r)) (blank : BlankAt J W r a ρ) : BlankAt J W r b (K*ρ*Kᴴ) := by
  intro u v off
  rw [Matrix.mul_apply,← (pack J W r).sum_comp]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [Matrix.mul_apply,← (pack J W r).sum_comp,Finset.sum_mul]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : x.2.1 a = InstrumentDilation.blank J
  · by_cases hy : y.2.1 a = InstrumentDilation.blank J
    · rcases off with h | h
      · rw [copy u x (by rwa [hx]),zero_mul,zero_mul]
      · rw [Matrix.conjTranspose_apply,copy v y (by rwa [hy]),star_zero,mul_zero]
    · rw [blank x y (Or.inr hy),mul_zero,zero_mul]
  · rw [blank x y (Or.inl hx),mul_zero,zero_mul]

theorem posterior_blank {Y : Type} [Fintype Y] (K : Instrument Y (D J W r)) (y : Y)
    {a b : Fin W} (copy : ∀ j, Carries J W r a b (K.kraus y j))
    (ρ : State (D J W r)) (blank : BlankAt J W r a ρ.density)
    (live : y ∈ (Quantum.law K ρ).support) : BlankAt J W r b (Quantum.posterior K ρ y).density := by
  have mass : (Quantum.law K ρ y).toReal ≠ 0 :=
    (ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp live) (PMF.apply_ne_top _ _)).ne'
  have weighted := Quantum.posterior_weight K ρ y
  intro u v off
  have zero : (∑ k, K.kraus y k * ρ.density * (K.kraus y k)ᴴ) (pack J W r u) (pack J W r v) = 0 := by
    rw [Matrix.sum_apply]
    exact Finset.sum_eq_zero (fun k _ => conjugate_blank J W r (copy k) ρ.density blank u v off)
  have step := congrArg (fun M : Operator (D J W r) => M (pack J W r u) (pack J W r v)) weighted
  rw [zero,Matrix.smul_apply,smul_eq_zero] at step
  exact step.resolve_left mass

open private OwfCommit.SourceStopExecution.Quantum.projector from OwfCommit.Recording.SourceStopExecution

/-- Even a read depending on the entire basis index is diagonal. At the
continuing slot the physical read is the coarse fingerprint, not its fiber. -/
theorem measure_carries {Y : Type} [Fintype Y] [DecidableEq Y] (read : Fin (D J W r) → Y) (y : Y)
    (j : Fin W) (k : Fin ((Quantum.measure read).rank y)) :
    Carries J W r j j ((Quantum.measure read).kraus y k) := by
  intro a b ne
  change (Matrix.diagonal fun q => if read q = y then (1 : ℂ) else 0) _ _ = 0
  exact Matrix.diagonal_apply_ne _ ((pack J W r).injective.ne (fun eq => ne (congrArg (fun p : Register J W r => p.2.1 j) eq)))

section Recorder

variable {sites padded estimates seeds indices fingerprints : ℕ} {Image : Type}
  (R : Operations sites padded (D J W r) estimates seeds indices fingerprints Image)
  (head : Fin W)

/-- Local Kraus conditions for the actual source operations. The estimate
acts on the base register, the trial on the active workspace, and each
conditional repair is followed by the same shift. -/
structure Locality : Prop where
  head_zero : head.val = 0
  estimate : ∀ e k j, Carries J W r j j (R.estimate.kraus e k)
  forward : R.lookahead = RetainedWorkspace.forward J W r head
  repair : ∀ e c g z ok k (old next : Fin W), old.val = next.val + 1 →
    Carries J W r old next ((R.repair e c g z).kraus ok k)

/-- The first `W-used` retained registers have never held a trial. -/
def BlankWindow (used : ℕ) (s : Memory (D J W r)) : Prop :=
  ∀ j : Fin W, j.val + used < W → BlankAt J W r j s.state.density

variable [Nonempty (Fin seeds)]

private theorem draw_live (s : Memory (D J W r)) (c : Fin padded) (e : Fin estimates)
    (g : Fin seeds) (z : Record indices fingerprints) (ok : Bool)
    (live : some (e,g,z,ok) ∈ (R.draw s c).support) :
    some e ∈ (Quantum.law R.estimate s.state).support ∧
      z ∈ (Quantum.law (Quantum.measure (R.read c g)) (R.prepared s.state e)).support ∧
      ok ∈ (Quantum.law (R.repair e c g z) (R.repairedInput s.state e c g z)).support := by
  by_cases alive : s.alive = true
  · simp only [Operations.draw,alive,Bool.not_true,Bool.false_eq_true,ite_false] at live
    obtain ⟨a,est,rest⟩ := (PMF.mem_support_bind_iff _ _ _).mp live
    cases a with
    | none => simp [PMF.support_pure] at rest
    | some e' =>
      obtain ⟨g',_,rest⟩ := (PMF.mem_support_bind_iff _ _ _).mp rest
      obtain ⟨z',record,rest⟩ := (PMF.mem_support_bind_iff _ _ _).mp rest
      obtain ⟨ok',repair,eq⟩ := (PMF.mem_support_map_iff _ _ _).mp rest
      cases eq
      exact ⟨est,record,repair⟩
  · have dead : s.alive = false := Bool.eq_false_iff.mpr alive
    simp [Operations.draw,dead,PMF.support_pure] at live

/-- One step may abort, or it may read a coarse record and run its real
conditional repair. The unused window shrinks by one in either case. -/
theorem advance_blank (locality : Locality J W r R head) (used : ℕ)
    (s : Memory (D J W r)) (c : Fin padded) (o : Outcome estimates seeds indices fingerprints)
    (blank : BlankWindow J W r used s) (live : o ∈ (R.draw s c).support) :
    BlankWindow J W r (used+1) (R.advance s c o) := by
  intro next fit
  cases o with
  | none => exact blank next (by omega)
  | some data =>
    rcases data with ⟨e,g,z,ok⟩
    obtain ⟨estimate,record,repair⟩ := draw_live J W r R s c e g z ok live
    let old : Fin W := ⟨next.val+1,by omega⟩
    have other : old ≠ head := by
      intro same
      have eq := congrArg Fin.val same
      rw [locality.head_zero] at eq
      simp [old] at eq
    have start := blank old (by change next.val+1+used < W; omega)
    have estimated := posterior_blank J W r R.estimate (some e) (fun k => locality.estimate _ k old)
      s.state start estimate
    have forwardCarries : Carries J W r old old (R.lookahead : Operator (D J W r)) := by
      rw [locality.forward]
      exact onSlot_carries J W r other _
    have prepared : BlankAt J W r old (R.prepared s.state e).density :=
      conjugate_blank J W r forwardCarries _ estimated
    have coarse := posterior_blank J W r (Quantum.measure (R.read c g)) z
      (measure_carries J W r (R.read c g) z old) _ prepared record
    have reversed : BlankAt J W r old (R.repairedInput s.state e c g z).density :=
      conjugate_blank J W r (carries_adj J W r forwardCarries) _ coarse
    exact posterior_blank J W r (R.repair e c g z) ok
      (fun k => locality.repair e c g z ok k old next rfl) _ reversed repair

/-- The physical logged checkpoint retains exactly the blank window
after its reached continuing steps, including dead memories. -/
theorem checkpoint_blank (locality : Locality J W r R head) (used T : ℕ)
    (s : Memory (D J W r)) (log : Kernel.Log (padded := padded) (Outcome := Outcome estimates seeds indices fingerprints))
    (tape : Fin T → Fin padded) (stop : Fin T)
    (blank : BlankWindow J W r used s) {out}
    (live : out ∈ (R.kernel.logged.checkpoint (s,log) T tape stop).support) :
    BlankWindow J W r (used+stop.val) out.1 := by
  induction T generalizing used s log out with
  | zero => exact stop.elim0
  | succ T ih =>
    refine Fin.cases ?_ (fun k => ?_) stop live
    · intro reached
      have same : out = (s,log) := by simpa [Kernel.checkpoint,PMF.support_pure] using reached
      simpa [same] using blank
    · intro reached
      simp only [Kernel.checkpoint,Fin.cases_succ,Kernel.logged,Operations.kernel] at reached
      obtain ⟨o,read,rest⟩ := (PMF.mem_support_bind_iff _ _ _).mp reached
      have result := ih (used+1) (R.advance s (tape 0) o) (log++[(tape 0,o)]) (Fin.tail tape) k
        (advance_blank J W r R head locality used s (tape 0) o blank read) rest
      simpa only [Fin.val_succ,show used+1+k.val = used+(k.val+1) by omega] using result

open private OwfCommit.SourceCapture.prefix_eq_checkpoint from OwfCommit.Recording.Coverage.SourceCapture

/-- The final estimate preserves the entire unused window. Failed estimates
or earlier aborts have no terminal posterior. -/
theorem atStop_blank (locality : Locality J W r R head) (used : ℕ)
    {T : ℕ} (s : Memory (D J W r)) (tape : Fin T → Fin padded) (stop : Fin T)
    (blank : BlankWindow J W r used s)
    {out : SourceCapture.Capture T padded (D J W r) estimates seeds indices fingerprints}
    (live : out ∈ (SourceCapture.atStop R s tape stop).support) {e : Fin estimates} {ρ : State (D J W r)}
    (terminal : out.terminal = some (e,ρ)) :
    ∀ j : Fin W, j.val+(used+out.stop.val) < W → BlankAt J W r j ρ.density := by
  rw [SourceCapture.atStop,OwfCommit.SourceCapture.prefix_eq_checkpoint] at live
  obtain ⟨p,reached,rest⟩ := (PMF.mem_support_bind_iff _ _ _).mp live
  obtain ⟨last,lastLive,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp rest
  change last = some (e,ρ) at terminal
  subst last
  obtain ⟨_,est,eq⟩ := SourceCapture.terminal_posterior R p.1 e ρ lastLive
  intro j fit
  have checkpoint := checkpoint_blank J W r R head locality used T s [] tape stop blank reached
  rw [eq]
  exact posterior_blank J W r R.estimate (some e) (fun k => locality.estimate _ k j) _ (checkpoint j fit) est

/-- Sampling the private time and source tape does not alter the
blank-window invariant of any returned physical posterior. -/
theorem measure_blank (locality : Locality J W r R head) (used : ℕ)
    {T : ℕ} [Nonempty (Fin T)] [Nonempty (Fin padded)] (s : Memory (D J W r))
    (blank : BlankWindow J W r used s)
    {out : SourceCapture.Capture T padded (D J W r) estimates seeds indices fingerprints}
    (live : out ∈ (SourceCapture.measure R s).support) {e : Fin estimates} {ρ : State (D J W r)}
    (terminal : out.terminal = some (e,ρ)) :
    ∀ j : Fin W, j.val+(used+out.stop.val) < W → BlankAt J W r j ρ.density := by
  obtain ⟨stop,_,rest⟩ := (PMF.mem_support_bind_iff _ _ _).mp live
  obtain ⟨tape,_,rest⟩ := (PMF.mem_support_bind_iff _ _ _).mp rest
  exact atStop_blank J W r R head locality used s tape stop blank rest terminal

end Recorder

section Initialize

private def initialCoord (reference : Fin r) (a : Fin d) : Fin (D J W r) :=
  pack J W r (a,fun _ : Fin W => InstrumentDilation.blank J,reference)

private def initialEmbed (reference : Fin r) : RewindCircuit.Rect d (D J W r) :=
  Matrix.of (fun p a => if p = initialCoord J W r reference a then 1 else 0)

private theorem initial_isometry (reference : Fin r) :
    (initialEmbed J W r reference)ᴴ * initialEmbed J W r reference = 1 := by
  ext a b : 1
  rw [Matrix.mul_apply,Finset.sum_eq_single (initialCoord J W r reference a)]
  · simp [initialEmbed,Matrix.conjTranspose_apply,initialCoord,Matrix.one_apply]
  · intro p _ ne
    simp [initialEmbed,Matrix.conjTranspose_apply,ne]
  · simp

/-- Start from the original sender state with all retained workspaces blank. -/
def initialized (reference : Fin r) (s : State d) : Memory (D J W r) :=
  RecorderLinearReplay.embedMemory (initialEmbed J W r reference) (initial_isometry J W r reference) ⟨true,s⟩

theorem initialized_blank (reference : Fin r) (s : State d) :
    BlankWindow J W r 0 (initialized J W r reference s) := by
  intro j _ p q outside
  let V := initialEmbed J W r reference
  have row (x : Register J W r) (h : x.2.1 j ≠ InstrumentDilation.blank J) (a : Fin d) :
      V (pack J W r x) a = 0 := by
    have off : pack J W r x ≠ initialCoord J W r reference a := by
      intro e
      exact h (congrArg (fun u : Register J W r => u.2.1 j) ((pack J W r).injective e))
    simp [V,initialEmbed,off]
  change (V * s.density * Vᴴ) (pack J W r p) (pack J W r q) = 0
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro a _
  rcases outside with h | h
  · have zero : (V*s.density) (pack J W r p) a = 0 := by
      rw [Matrix.mul_apply]
      simp only [row p h,zero_mul,Finset.sum_const_zero]
    rw [zero,zero_mul]
  · rw [Matrix.conjTranspose_apply,row q h,star_zero,mul_zero]

end Initialize

section Lift

open private OwfCommit.RetainedWorkspace.lift from OwfCommit.Simulation.RetainedWorkspace

private abbrev Spectators := (Fin W → Work J) × Fin r

private def dataOrder : Fin (D J W r) ≃ Fin d × Fin (Fintype.card (Spectators J W r)) :=
  (pack J W r).symm.trans (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin _))

/-- Enlarge a data operator by identity on all retained workspaces. -/
def onData : Operator d →ₗ[ℂ] Operator (D J W r) :=
  (Matrix.reindexLinearEquiv ℂ ℂ (dataOrder J W r).symm (dataOrder J W r).symm).toLinearMap.comp
    (Matrix.kroneckerBilinear.flip (1 : Operator (Fintype.card (Spectators J W r))))

private theorem onData_eq (M : Operator d) : onData J W r M =
    (M ⊗ₖ (1 : Operator (Fintype.card (Spectators J W r)))).submatrix (dataOrder J W r) (dataOrder J W r) := rfl

private theorem onData_adj (M : Operator d) :
    onData J W r Mᴴ = (onData J W r M)ᴴ := by
  simp only [onData_eq,Matrix.conjTranspose_submatrix,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]

private theorem onData_mul (M N : Operator d) :
    onData J W r (M*N) = onData J W r M * onData J W r N := by
  rw [onData_eq,onData_eq,onData_eq,Matrix.submatrix_mul_equiv,← Matrix.mul_kronecker_mul,Matrix.one_mul]

private theorem onData_one : onData J W r 1 = 1 := by
  rw [onData_eq,Matrix.one_kronecker_one,Matrix.submatrix_one_equiv]

theorem onData_carries (j : Fin W) (M : Operator d) : Carries J W r j j (onData J W r M) := by
  intro u v ne
  have spectatorNe : u.2 ≠ v.2 := fun eq => ne (congrArg (fun p : Spectators J W r => p.1 j) eq)
  rw [onData_eq]
  simp [dataOrder,Matrix.submatrix_apply,spectatorNe]

/-- Its Kraus operators retain all workspace registers, including the
currently active one on which the fresh terminal trial will run. -/
def liftEstimate {E : Type} [Fintype E] (estimate : Instrument E d) : Instrument E (D J W r) where
  rank := estimate.rank
  kraus y k := onData J W r (estimate.kraus y k)
  complete := by
    simp only [← onData_adj,← onData_mul,← map_sum,estimate.complete,onData_one]

variable (shift : Matrix.unitaryGroup (Fin (D J W r)) ℂ)

/-- Execute the conditional repair, then move the used workspace to the
back of the retained register by the supplied reversible slot rotation. -/
def repairAndShift (repair : Instrument Bool (D J W r)) : Instrument Bool (D J W r) where
  rank := repair.rank
  kraus y k := (shift : Operator (D J W r)) * repair.kraus y k
  complete := by
    have inverse : (shift : Operator (D J W r))ᴴ * (shift : Operator (D J W r)) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp shift.property
    have equal (K : Operator (D J W r)) :
        ((shift : Operator (D J W r)) * K)ᴴ * ((shift : Operator (D J W r)) * K) = Kᴴ * K := by
      rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc _ (shift : Operator (D J W r)) K,
        inverse,Matrix.one_mul]
    simp only [equal,repair.complete]

variable {sites padded estimates seeds indices fingerprints : ℕ} {Image : Type}
  (single : Operations sites padded (d * InstrumentDilation.workspace J) estimates seeds indices fingerprints Image)
  (head : Fin W) (estimate : Instrument (Option (Fin estimates)) d)

private def activeBasis (j : Fin (D J W r)) : Fin (d * InstrumentDilation.workspace J) :=
  (split J W r head ((pack J W r).symm j)).1

/-- Install the same native fingerprint decoder on the active trial.
The older quantum workspaces stay in the physical state. -/
def retained : Operations sites padded (D J W r) estimates seeds indices fingerprints Image where
  estimate := liftEstimate J W r estimate
  lookahead := RetainedWorkspace.forward J W r head
  accepted := single.accepted ∘ activeBasis J W r head
  index c := single.index c ∘ activeBasis J W r head
  image c := single.image c ∘ activeBasis J W r head
  heavy := single.heavy
  fingerprint := single.fingerprint
  repair e c g z := repairAndShift J W r shift (OwfCommit.RetainedWorkspace.lift J W r head (single.repair e c g z))

theorem retained_read (c : Fin padded) (g : Fin seeds) :
    (retained J W r shift single head estimate).read c g = single.read c g ∘ activeBasis J W r head := rfl

/-- Structural construction of the operations used by the checkpoint
theorem. The shift transports the next workspace exactly as a permutation. -/
theorem retained_locality (headZero : head.val = 0)
    (shiftCopy : ∀ old next : Fin W, old.val = next.val+1 → Carries J W r old next shift) :
    Locality J W r (retained J W r shift single head estimate) head := by
  refine ⟨headZero,fun y k j => onData_carries J W r j _,rfl,?_⟩
  intro e c g z ok k old next h
  have spectator : old ≠ head := by
    intro eq
    rw [eq,headZero] at h
    omega
  exact carries_mul J W r (shiftCopy old next h) (onSlot_carries J W r spectator _)

end Lift

section Cyclic

open HeavySlotRotation
open private OwfCommit.HeavySlotRotation.perm_entry from OwfCommit.Recording.HeavySources.SlotRotation

theorem rearrange_carries (σ : Equiv.Perm (Fin W)) (j : Fin W) :
    Carries J W r (σ j) j (rearrangeGate J W r σ) := by
  intro u v ne
  have different : (packed J W r σ).symm (pack J W r u) ≠ pack J W r v := by
    intro eq
    have source : (basis J W r σ).symm u = v := (pack J W r).injective (by simpa [packed] using eq)
    have coordinates := congrArg (fun x : Register J W r => x.2.1 (σ j)) source
    exact ne (by simpa [basis,Function.comp_def] using coordinates)
  let perm : Equiv.Perm (Fin (D J W r)) := (packed J W r σ).symm
  change (perm.permMatrix ℂ) (pack J W r u) (pack J W r v) = 0
  rw [OwfCommit.HeavySlotRotation.perm_entry,ite_eq_right different]

variable [NeZero W]

omit [NeZero W] in
theorem advanceGate_carries (old next : Fin W) (prev : old.val = next.val + 1) :
    Carries J W r old next (advanceGate J W r) := by
  have step : finRotate W next = old := by
    apply Fin.ext
    rw [finRotate_apply,Fin.val_add]
    have two : 1 < W := by have := old.isLt; omega
    rw [Fin.val_one', Nat.mod_eq_of_lt two, ← prev, Nat.mod_eq_of_lt old.isLt]
  rw [← step]
  exact rearrange_carries J W r (finRotate W) next

variable {sites padded estimates seeds indices fingerprints : ℕ} {Image : Type}
  (single : Operations sites padded (d * InstrumentDilation.workspace J) estimates seeds indices fingerprints Image)
  (estimate : Instrument (Option (Fin estimates)) d)

/-- The actual retained-slot recorder uses one fixed lookahead and one
fixed reversible advance, including when the same source is chosen again. -/
def cyclic : Operations sites padded (D J W r) estimates seeds indices fingerprints Image :=
  retained J W r (advanceGate J W r) single 0 estimate

theorem cyclic_locality : Locality J W r (cyclic J W r single estimate) 0 := by
  apply retained_locality J W r
  · simp
  · exact advanceGate_carries J W r

variable [Nonempty (Fin seeds)]

/-- On a reached terminal estimate the initialized native recorder still
has the correct unmodified blank window, despite every earlier repair. -/
theorem cyclic_measure_blank {T : ℕ} [Nonempty (Fin T)] [Nonempty (Fin padded)]
    (reference : Fin r) (s : State d)
    {out : SourceCapture.Capture T padded (D J W r) estimates seeds indices fingerprints}
    (live : out ∈ (SourceCapture.measure (cyclic J W r single estimate) (initialized J W r reference s)).support)
    {e : Fin estimates} {ρ : State (D J W r)} (terminal : out.terminal = some (e,ρ)) :
    ∀ j : Fin W, j.val + out.stop.val < W → BlankAt J W r j ρ.density := by
  simpa only [Nat.zero_add] using measure_blank J W r (cyclic J W r single estimate) 0
    (cyclic_locality J W r single estimate) 0 (initialized J W r reference s)
    (initialized_blank J W r reference s) live terminal

theorem cyclic_terminal_head_blank {T : ℕ} [Nonempty (Fin T)] [Nonempty (Fin padded)] (fits : T ≤ W)
    (reference : Fin r) (s : State d)
    {out : SourceCapture.Capture T padded (D J W r) estimates seeds indices fingerprints}
    (live : out ∈ (SourceCapture.measure (cyclic J W r single estimate) (initialized J W r reference s)).support)
    {e : Fin estimates} {ρ : State (D J W r)} (terminal : out.terminal = some (e,ρ)) :
    BlankAt J W r 0 ρ.density := by
  apply cyclic_measure_blank J W r single estimate reference s live terminal
  simpa using out.stop.isLt.trans_le fits

end Cyclic

end
end OwfCommit.HeavyHistoryWorkspace
