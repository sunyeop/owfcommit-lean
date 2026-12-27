import OwfCommit.Quantum.InstrumentComposition
import OwfCommit.Quantum.InstrumentDilation
import OwfCommit.Recording.GroupedRepair

/-!
# Quantum instruments for a stopped recorder

Each complete cycle saves an estimate and a trial outcome before reversing the trial and
repairing the state. A fresh probe after the stopping estimate agrees branch by branch with
the corresponding lookahead experiment, including the state of an external reference.
-/
namespace OwfCommit.RecorderInstrument

open ClassicalInteraction InstrumentComposition Matrix
open scoped ENNReal Kronecker

noncomputable section

set_option maxHeartbeats 250000

private def label {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ}
    (I : Instrument X d) (f : X → Y) : Instrument Y d :=
  thenBranch I fun x => sample (PMF.pure (f x)) d

private theorem label_at {X Y : Type} [Fintype X] [Fintype Y] {d r : ℕ}
    (I : Instrument X d) (f : X → Y) (hf : Function.Injective f) (x : X)
    (ρ : JointOperator d r) : (label I f).branch (f x) ρ = I.branch x ρ := by
  classical
  rw [label, thenBranch_branch, Finset.sum_eq_single x]
  · rw [sample_branch]
    simp
  · intro y _ hy
    rw [sample_branch]
    simp [show f x ≠ f y from fun he => hy (hf he).symm]
  · simp

private theorem label_off {X Y : Type} [Fintype X] [Fintype Y] {d r : ℕ}
    (I : Instrument X d) (f : X → Y) (y : Y) (hy : ∀ x, y ≠ f x)
    (ρ : JointOperator d r) : (label I f).branch y ρ = 0 := by
  classical
  rw [label, thenBranch_branch]
  simp [sample_branch, PMF.pure_apply, hy]

private def follow {X Z : Type} {Y : X → Type} [Fintype X] [Fintype Z] [∀ x, Fintype (Y x)]
    {d : ℕ} (I : Instrument X d) (next : (x : X) → Instrument (Y x) d)
    (combine : (x : X) → Y x → Z) : Instrument Z d :=
  thenBranch I fun x => label (next x) (combine x)

private theorem follow_at {X Z : Type} {Y : X → Type} [Fintype X] [Fintype Z]
    [∀ x, Fintype (Y x)] {d r : ℕ} (I : Instrument X d) (next : (x : X) → Instrument (Y x) d)
    (combine : (x : X) → Y x → Z) (parent : Z → X)
    (hp : ∀ x y, parent (combine x y) = x) (hi : ∀ x, Function.Injective (combine x))
    (x : X) (y : Y x) (ρ : JointOperator d r) :
    (follow I next combine).branch (combine x y) ρ = (next x).branch y (I.branch x ρ) := by
  classical
  rw [follow, thenBranch_branch, Finset.sum_eq_single x]
  · exact label_at _ _ (hi x) y _
  · intro x' _ ne
    apply label_off
    intro y' equal
    exact ne ((hp x' y').symm.trans ((congrArg parent equal).symm.trans (hp x y)))
  · simp

private def keepLabel {X : Type} [Fintype X] {d : ℕ} (I : Instrument X d)
    (next : X → Instrument Unit d) : Instrument X d :=
  follow I next fun x _ => x

private theorem keepLabel_at {X : Type} [Fintype X] {d r : ℕ} (I : Instrument X d)
    (next : X → Instrument Unit d) (x : X) (ρ : JointOperator d r) :
    (keepLabel I next).branch x ρ = (next x).branch () (I.branch x ρ) :=
  follow_at I next (fun x _ => x) id (fun _ _ => rfl) (fun _ => fun _ _ _ => Subsingleton.elim _ _) x () ρ

private def followSigma {X : Type} {Y : X → Type} [Fintype X] [∀ x, Fintype (Y x)]
    {d : ℕ} (I : Instrument X d) (next : (x : X) → Instrument (Y x) d) :
    Instrument (Σ x : X, Y x) d :=
  follow I next Sigma.mk

private theorem followSigma_at {X : Type} {Y : X → Type} [Fintype X] [∀ x, Fintype (Y x)]
    {d r : ℕ} (I : Instrument X d) (next : (x : X) → Instrument (Y x) d)
    (x : X) (y : Y x) (ρ : JointOperator d r) :
    (followSigma I next).branch ⟨x,y⟩ ρ = (next x).branch y (I.branch x ρ) :=
  follow_at I next Sigma.mk Sigma.fst (fun _ _ => rfl)
    (fun _ _ _ eq => eq_of_heq (Sigma.mk.inj eq).2) x y ρ

private def appendRead {H E Y : Type} [Fintype H] [Fintype E] [Fintype Y] {d : ℕ}
    (I : Instrument (H × E) d) (J : Instrument Y d) : Instrument (H × E × Y) d :=
  follow I (fun _ => J) fun t y => (t.1,t.2,y)

private theorem appendRead_at {H E Y : Type} [Fintype H] [Fintype E] [Fintype Y] {d r : ℕ}
    (I : Instrument (H × E) d) (J : Instrument Y d) (h : H) (e : E) (y : Y)
    (ρ : JointOperator d r) :
    (appendRead I J).branch (h,e,y) ρ = J.branch y (I.branch (h,e) ρ) :=
  follow_at I (fun _ => J) (fun (t : H × E) y => (t.1,t.2,y))
    (fun (t : H × E × Y) => (t.1,t.2.1)) (fun _ _ => rfl)
    (fun _ _ _ eq => congrArg (fun t : H × E × Y => t.2.2) eq) (h,e) y ρ

private theorem trace_unit {d r : ℕ} (I : Instrument Unit d) (ρ : JointOperator d r) :
    (I.branch () ρ).trace = ρ.trace := by
  simpa only [Fintype.sum_unique] using I.sum_branch_trace ρ

/-- Each slot retains the estimate and candidate, including the failure mark. -/
def History (E A : Type) : ℕ → Type
  | 0 => Unit
  | k+1 => (E × Option A) × History E A k

instance historyFintype {E A : Type} [Fintype E] [Fintype A] : (k : ℕ) → Fintype (History E A k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k+1 =>
    letI : Fintype (History E A k) := historyFintype k
    inferInstanceAs (Fintype ((E × Option A) × History E A k))

/-- Preserve order and repeated strings, skipping exactly the failed trials. -/
def History.candidates {E A : Type} : (k : ℕ) → History E A k → List A
  | 0, _ => []
  | k+1, ((_, none), h) => History.candidates k h
  | k+1, ((_, some a), h) => a :: History.candidates k h

def History.record {E A : Type} : (k : ℕ) → History E A k → Fin k → E × Option A
  | 0, _, j => j.elim0
  | k+1, (head, tail), j => Fin.cases head (History.record k tail) j

theorem History.candidates_length_le {E A : Type} (k : ℕ) (h : History E A k) :
    (History.candidates k h).length ≤ k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    obtain ⟨⟨e, a⟩, h⟩ := h
    cases a with
    | none => exact (ih h).trans (Nat.le_succ _)
    | some _ => exact Nat.succ_le_succ (ih h)

/-- Local preparation, estimation, reflected opening, reversal and repair.
The analytic error guarantee for the chosen repair is a separate contract. -/
structure Plan (Ω E A : Type) (d : ℕ) [Fintype Ω] [Fintype E] [Fintype A] where
  root : Instrument Ω d
  estimate : Ω → Instrument E d
  trial : Ω → Instrument (Option A) d
  reverse : Ω → Option A → Instrument Unit d
  repair : Ω → E → Option A → Instrument Unit d

variable {Ω E A : Type} [Fintype Ω] [Fintype E] [Fintype A] {d r : ℕ}

namespace Plan

variable (P : Plan Ω E A d)

/-- The estimate at the stop is followed by a fresh trial through verification. -/
def terminal (ω : Ω) : Instrument (E × Option A) d :=
  follow (P.estimate ω) (fun _ => P.trial ω) Prod.mk

theorem terminal_branch (ω : Ω) (e : E) (a : Option A) (ρ : JointOperator d r) :
    (P.terminal ω).branch (e,a) ρ = (P.trial ω).branch a ((P.estimate ω).branch e ρ) :=
  follow_at _ _ Prod.mk Prod.fst (fun _ _ => rfl)
    (fun _ _ _ h => congrArg Prod.snd h) e a ρ

/-- A full cycle reverses the trial and repairs after recording its outcome. -/
def cycle (ω : Ω) : Instrument (E × Option A) d :=
  keepLabel (P.terminal ω) fun p =>
    thenBranch (P.reverse ω p.2) fun _ => P.repair ω p.1 p.2

theorem cycle_branch (ω : Ω) (e : E) (a : Option A) (ρ : JointOperator d r) :
    (P.cycle ω).branch (e,a) ρ =
      (P.repair ω e a).branch () ((P.reverse ω a).branch () ((P.terminal ω).branch (e,a) ρ)) := by
  rw [cycle, keepLabel_at, thenBranch_branch, Fintype.sum_unique]

theorem cycle_branch_trace (ω : Ω) (e : E) (a : Option A) (ρ : JointOperator d r) :
    ((P.cycle ω).branch (e,a) ρ).trace = ((P.terminal ω).branch (e,a) ρ).trace := by
  rw [cycle_branch, trace_unit, trace_unit]

/-- Compose complete cycles and save every classical record in order. -/
def runCycles (ω : Ω) : (j : ℕ) → Instrument (History E A j) d
  | 0 => sample (PMF.pure ()) d
  | k+1 => follow (P.cycle ω) (fun _ => runCycles ω k) Prod.mk

@[simp] theorem prefix_zero_branch (ω : Ω) (ρ : JointOperator d r) :
    (P.runCycles ω 0).branch () ρ = ρ := by
  change (sample (PMF.pure ()) d).branch () ρ = ρ
  rw [sample_branch]
  simp

theorem prefix_succ_branch (ω : Ω) (k : ℕ) (c : E × Option A) (h : History E A k)
    (ρ : JointOperator d r) :
    (P.runCycles ω (k+1)).branch (c,h) ρ = (P.runCycles ω k).branch h ((P.cycle ω).branch c ρ) :=
  follow_at _ _ Prod.mk Prod.fst (fun _ _ => rfl)
    (fun _ _ _ eq => congrArg Prod.snd eq) c h ρ

/-- Live control checks the stop counter before each iteration. At zero it
estimates and returns before conducting another trial. -/
def liveStoppedAt (ω : Ω) : (j : ℕ) → Instrument (History E A j × E) d
  | 0 => label (P.estimate ω) (fun e => ((),e))
  | k+1 => follow (P.cycle ω) (fun _ => liveStoppedAt ω k) fun c t => ((c,t.1),t.2)

theorem liveStoppedAt_branch (ω : Ω) (j : ℕ) (h : History E A j) (e : E)
    (ρ : JointOperator d r) :
    (P.liveStoppedAt ω j).branch (h,e) ρ = (P.estimate ω).branch e ((P.runCycles ω j).branch h ρ) := by
  induction j generalizing ρ with
  | zero =>
    cases h
    rw [prefix_zero_branch]
    exact label_at _ (fun v => ((),v)) (fun _ _ eq => congrArg (fun z : Unit × E => z.2) eq) e ρ
  | succ k ih =>
    obtain ⟨c,h⟩ := h
    have step := follow_at (P.cycle ω) (fun _ => P.liveStoppedAt ω k)
      (fun c t => ((c,t.1),t.2)) (fun t => t.1.1) (fun _ _ => rfl)
      (fun _ _ _ eq => Prod.ext
        (congrArg (fun t : History E A (k+1) × E => t.1.2) eq)
        (congrArg (fun t : History E A (k+1) × E => t.2) eq)) c (h,e) ρ
    change (P.liveStoppedAt ω (k+1)).branch ((c,h),e) ρ = _ at step
    rw [step, ih, prefix_succ_branch]

/-- Append a fresh probe to the state returned by the live stopped recorder. -/
def liveProbeAt (ω : Ω) (j : ℕ) : Instrument (History E A j × E × Option A) d :=
  appendRead (P.liveStoppedAt ω j) (P.trial ω)

theorem liveProbeAt_branch (ω : Ω) (j : ℕ) (h : History E A j) (e : E) (a : Option A)
    (ρ : JointOperator d r) : (P.liveProbeAt ω j).branch (h,e,a) ρ =
      (P.trial ω).branch a ((P.liveStoppedAt ω j).branch (h,e) ρ) :=
  appendRead_at (P.liveStoppedAt ω j) (P.trial ω) h e a ρ

/-- Run exactly the sampled number of complete cycles, then a fresh
estimate and terminal trial. -/
def lookaheadAt (ω : Ω) (j : ℕ) : Instrument (History E A j × E × Option A) d :=
  follow (P.runCycles ω j) (fun _ => P.terminal ω) Prod.mk

theorem lookaheadAt_branch (ω : Ω) (j : ℕ) (h : History E A j) (e : E) (a : Option A)
    (ρ : JointOperator d r) : (P.lookaheadAt ω j).branch (h,e,a) ρ =
      (P.terminal ω).branch (e,a) ((P.runCycles ω j).branch h ρ) :=
  follow_at _ _ Prod.mk Prod.fst (fun _ _ => rfl)
    (fun _ _ _ eq => congrArg Prod.snd eq) h (e,a) ρ

theorem liveProbeAt_branch_eq_lookaheadAt (ω : Ω) (j : ℕ) (h : History E A j)
    (e : E) (a : Option A) (ρ : JointOperator d r) :
    (P.liveProbeAt ω j).branch (h,e,a) ρ = (P.lookaheadAt ω j).branch (h,e,a) ρ := by
  rw [liveProbeAt_branch, liveStoppedAt_branch, lookaheadAt_branch, terminal_branch]

/-- The full virtual history, with no stopping. -/
def virtual (W : ℕ) : Instrument (Σ _ : Ω, History E A W) d :=
  followSigma P.root (fun ω => P.runCycles ω W)

theorem virtual_branch (W : ℕ) (ω : Ω) (h : History E A W) (ρ : JointOperator d r) :
    (P.virtual W).branch ⟨ω,h⟩ ρ = (P.runCycles ω W).branch h (P.root.branch ω ρ) :=
  followSigma_at (Y := fun _ : Ω => History E A W) P.root (fun ω => P.runCycles ω W) ω h ρ

end Plan

abbrev FineOutcome (Ω E A B : Type) (W : ℕ) := Σ _ : Ω, Σ j : Fin W, History E A j.val × E × Option B

abbrev Outcome (Ω E A : Type) (W : ℕ) := FineOutcome Ω E A A W

abbrev StoppedOutcome (Ω E A : Type) (W : ℕ) := Σ _ : Ω, Σ j : Fin W, History E A j.val × E

namespace Plan

variable (P : Plan Ω E A d) (W : ℕ) [NeZero W]

private def slot {d : ℕ} : Instrument (Fin W) d := sample (PMF.uniformOfFintype (Fin W)) d

private theorem slot_branch (j : Fin W) (ρ : JointOperator d r) :
    (slot W).branch j ρ = (W : ℝ)⁻¹ • ρ := by
  simp only [slot, sample_branch, PMF.uniformOfFintype_apply, Fintype.card_fin,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- The live recorder returns just after its last estimate. It has not yet
run the verification trial at the stopping index. -/
def liveStopped : Instrument (StoppedOutcome Ω E A W) d :=
  followSigma P.root (fun ω => followSigma (slot W) (fun j => P.liveStoppedAt ω j.val))

theorem liveStopped_branch (ω : Ω) (j : Fin W) (h : History E A j.val) (e : E)
    (ρ : JointOperator d r) : (P.liveStopped W).branch ⟨ω,j,h,e⟩ ρ =
      (W : ℝ)⁻¹ • (P.liveStoppedAt ω j.val).branch (h,e) (P.root.branch ω ρ) := by
  unfold liveStopped
  rw [followSigma_at, followSigma_at, slot_branch, branch_smul]

private def stopped {B : Type} [Fintype B]
    (atSlot : (ω : Ω) → (j : ℕ) → Instrument (History E A j × E × Option B) d) :
    Instrument (FineOutcome Ω E A B W) d :=
  followSigma P.root (fun ω => followSigma (slot W) (fun j => atSlot ω j.val))

private theorem stopped_branch {B : Type} [Fintype B]
    (atSlot : (ω : Ω) → (j : ℕ) → Instrument (History E A j × E × Option B) d)
    (ω : Ω) (j : Fin W) (h : History E A j.val) (e : E) (a : Option B) (ρ : JointOperator d r) :
    (P.stopped W atSlot).branch ⟨ω,j,h,e,a⟩ ρ =
      (W : ℝ)⁻¹ • (atSlot ω j.val).branch (h,e,a) (P.root.branch ω ρ) := by
  unfold stopped
  rw [followSigma_at, followSigma_at, slot_branch, branch_smul]

/-- The slot is sampled independently after fresh root messages. Its label
is retained internally and the cycle instruments cannot read it. -/
def liveProbe : Instrument (Outcome Ω E A W) d := P.stopped W P.liveProbeAt

/-- Fresh root preparation, complete cycles, and the terminal trial. -/
def lookahead : Instrument (Outcome Ω E A W) d := P.stopped W P.lookaheadAt

theorem liveProbe_branch (ω : Ω) (j : Fin W) (h : History E A j.val) (e : E) (a : Option A)
    (ρ : JointOperator d r) : (P.liveProbe W).branch ⟨ω,j,h,e,a⟩ ρ =
      (W : ℝ)⁻¹ • (P.liveProbeAt ω j.val).branch (h,e,a) (P.root.branch ω ρ) :=
  P.stopped_branch W _ ω j h e a ρ

theorem liveProbe_after_stop (ω : Ω) (j : Fin W) (h : History E A j.val) (e : E) (a : Option A)
    (ρ : JointOperator d r) : (P.liveProbe W).branch ⟨ω,j,h,e,a⟩ ρ =
      (P.trial ω).branch a ((P.liveStopped W).branch ⟨ω,j,h,e⟩ ρ) := by
  rw [liveProbe_branch, liveStopped_branch, liveProbeAt_branch, branch_smul]

theorem lookahead_branch (ω : Ω) (j : Fin W) (h : History E A j.val) (e : E) (a : Option A)
    (ρ : JointOperator d r) : (P.lookahead W).branch ⟨ω,j,h,e,a⟩ ρ =
      (W : ℝ)⁻¹ • (P.lookaheadAt ω j.val).branch (h,e,a) (P.root.branch ω ρ) :=
  P.stopped_branch W _ ω j h e a ρ

theorem liveProbe_branch_eq_lookahead (z : Outcome Ω E A W) (ρ : JointOperator d r) :
    (P.liveProbe W).branch z ρ = (P.lookahead W).branch z ρ := by
  rcases z with ⟨ω,j,h,e,a⟩
  rw [liveProbe_branch, lookahead_branch, liveProbeAt_branch_eq_lookaheadAt]

theorem liveProbe_test_eq_lookahead (ρ : JointOperator d r)
    (test : Outcome Ω E A W → JointOperator d r → ℝ) :
    (∑ z, test z ((P.liveProbe W).branch z ρ)) = ∑ z, test z ((P.lookahead W).branch z ρ) := by
  simp only [liveProbe_branch_eq_lookahead]

variable {B : Type} [Fintype B] (fine : Ω → Instrument (Option B) d)

/-- A fine opening is read only at the fresh terminal trial. Earlier
cycles perform the same coarse measurements as the live recorder. -/
def lookaheadFineAt (ω : Ω) (j : ℕ) : Instrument (History E A j × E × Option B) d :=
  follow (P.runCycles ω j)
    (fun _ => follow (P.estimate ω) (fun _ => fine ω) Prod.mk) Prod.mk

theorem lookaheadFineAt_branch (ω : Ω) (j : ℕ) (h : History E A j) (e : E)
    (b : Option B) (ρ : JointOperator d r) :
    (P.lookaheadFineAt fine ω j).branch (h,e,b) ρ =
      (fine ω).branch b ((P.estimate ω).branch e ((P.runCycles ω j).branch h ρ)) := by
  unfold lookaheadFineAt
  rw [follow_at _ _ Prod.mk Prod.fst (fun _ _ => rfl)
    (fun _ _ _ eq => congrArg Prod.snd eq) h (e,b) ρ]
  exact follow_at _ _ Prod.mk Prod.fst (fun _ _ => rfl)
    (fun _ _ _ eq => congrArg Prod.snd eq) e b _

def lookaheadFine : Instrument (FineOutcome Ω E A B W) d := P.stopped W (P.lookaheadFineAt fine)

theorem lookaheadFine_branch (ω : Ω) (j : Fin W) (h : History E A j.val) (e : E)
    (b : Option B) (ρ : JointOperator d r) :
    (P.lookaheadFine W fine).branch ⟨ω,j,h,e,b⟩ ρ = (W : ℝ)⁻¹ •
      (fine ω).branch b ((P.estimate ω).branch e ((P.runCycles ω j.val).branch h (P.root.branch ω ρ))) := by
  rw [lookaheadFine, stopped_branch, lookaheadFineAt_branch]

/-- Compare the traces of the terminal records through a local refinement of
the same trial, without refining the quantum state of any earlier cycle. -/
theorem lookahead_trace_fine [DecidableEq A] (coarse : Option B → Option A)
    (localTrace : ∀ (ω : Ω) (a : Option A) (σ : JointOperator d r),
      ((P.trial ω).branch a σ).trace =
        ∑ b, if coarse b = a then ((fine ω).branch b σ).trace else 0)
    (ω : Ω) (j : Fin W) (h : History E A j.val) (e : E) (a : Option A)
    (ρ : JointOperator d r) :
    ((P.lookahead W).branch ⟨ω,j,h,e,a⟩ ρ).trace =
      ∑ b, if coarse b = a then ((P.lookaheadFine W fine).branch ⟨ω,j,h,e,b⟩ ρ).trace else 0 := by
  rw [lookahead_branch, lookaheadAt_branch, terminal_branch, Matrix.trace_smul,
    localTrace, Finset.smul_sum]
  simp_rw [lookaheadFine_branch, Matrix.trace_smul, smul_ite, smul_zero]

end Plan

section Coherent

variable {Y : Type} [Fintype Y]

/-- Undo an initialized coherent instrument before any private record is
read. The reference is acted on by the identity in both directions. -/
def uncompute (I : Instrument Y d) (ρ : JointOperator (d * InstrumentDilation.workspace I) r) :
    JointOperator d r :=
  let J := InstrumentDilation.embed I ⊗ₖ (1 : Operator r)
  Jᴴ * ρ * J

theorem uncompute_apply (I : Instrument Y d) (ρ : JointOperator d r) :
    uncompute I (InstrumentDilation.apply I ρ) = ρ := by
  let J := InstrumentDilation.embed I ⊗ₖ (1 : Operator r)
  have isometry : Jᴴ * J = 1 := by
    unfold J
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, InstrumentDilation.embed_isometry, Matrix.one_mul,
      Matrix.one_kronecker_one]
  change Jᴴ * (J * ρ * Jᴴ) * J = ρ
  calc
    _ = (Jᴴ * J) * ρ * (Jᴴ * J) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [isometry, Matrix.one_mul, Matrix.mul_one]

/-- One explicit unitary on a padded workspace for a rectangular isometry. -/
private def paddedMatrix {e : ℕ} (J : RewindCircuit.Rect d e) : Operator (d + e) :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (0 : Operator d) Jᴴ J (1 - J * Jᴴ))

private theorem paddedMatrix_gram {e : ℕ} (J : RewindCircuit.Rect d e) (iso : Jᴴ * J = 1) :
    (paddedMatrix J)ᴴ * paddedMatrix J = 1 := by
  let C : Operator e := 1 - J * Jᴴ
  let U := Matrix.fromBlocks (0 : Operator d) Jᴴ J C
  have Cstar : Cᴴ = C := by simp [C, Matrix.conjTranspose_mul]
  have zeroRight : Jᴴ * C = 0 := by
    change Jᴴ * (1 - J * Jᴴ) = 0
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, iso, Matrix.one_mul, Matrix.mul_one, sub_self]
  have zeroLeft : C * J = 0 := by
    change (1 - J * Jᴴ) * J = 0
    rw [Matrix.sub_mul, Matrix.mul_assoc, iso, Matrix.mul_one, Matrix.one_mul, sub_self]
  have CC : J * Jᴴ + C * C = 1 := by
    have hc : C * C = C := by
      change C * (1 - J * Jᴴ) = C
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, zeroLeft, Matrix.zero_mul, Matrix.mul_one, sub_zero]
    rw [hc]
    change J * Jᴴ + (1 - J * Jᴴ) = 1
    abel
  have Ustar : Uᴴ = U := by
    dsimp only [U]
    rw [Matrix.fromBlocks_conjTranspose, Cstar, Matrix.conjTranspose_zero,
      Matrix.conjTranspose_conjTranspose]
  have Uunitary : Uᴴ * U = 1 := by
    rw [Ustar]
    dsimp only [U]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, iso,
      zeroRight, zeroLeft, CC, Matrix.fromBlocks_one]
  let i : Fin d ⊕ Fin e ≃ Fin (d + e) :=
    finSumFinEquiv
  change (Matrix.reindex i i U)ᴴ * Matrix.reindex i i U = 1
  rw [Matrix.conjTranspose_reindex, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv, Uunitary, Matrix.submatrix_one_equiv]

def paddedGate (I : Instrument Y d) :
    Matrix.unitaryGroup (Fin (d + d * InstrumentDilation.workspace I)) ℂ :=
  ⟨paddedMatrix (InstrumentDilation.embed I),
    Matrix.mem_unitaryGroup_iff'.mpr (paddedMatrix_gram _ (InstrumentDilation.embed_isometry I))⟩

def paddedInput (I : Instrument Y d) :
    RewindCircuit.Rect d (d + d * InstrumentDilation.workspace I) := fun i j =>
  match finSumFinEquiv.symm i with
  | .inl k => (1 : Operator d) k j
  | .inr _ => 0

def paddedOutput (I : Instrument Y d) :
    RewindCircuit.Rect d (d + d * InstrumentDilation.workspace I) := fun i j =>
  match finSumFinEquiv.symm i with
  | .inl _ => 0
  | .inr k => InstrumentDilation.embed I k j

/-- Recover the private outcome and Kraus label in the prepared block. The
unused input sector has the distinguished blank label. -/
def paddedRecord (I : Instrument Y d) (i : Fin (d + d * InstrumentDilation.workspace I)) :
    InstrumentDilation.Record I :=
  match finSumFinEquiv.symm i with
  | .inl _ => none
  | .inr k => ((InstrumentDilation.coordinate I).symm k).2

theorem paddedGate_initialized (I : Instrument Y d) :
    (paddedGate I : Operator _) * paddedInput I = paddedOutput I := by
  let e : Fin d ⊕ Fin (d * InstrumentDilation.workspace I) ≃ Fin (d + d * InstrumentDilation.workspace I) :=
    finSumFinEquiv
  ext i j : 1
  rw [Matrix.mul_apply, ← e.sum_comp]
  obtain ⟨i, rfl⟩ := e.surjective i
  cases i <;> simp [e, paddedGate, paddedMatrix, paddedInput, paddedOutput, Matrix.reindex_apply,
    Matrix.fromBlocks, Fintype.sum_sum_type, Matrix.one_apply]

theorem paddedGate_uncompute (I : Instrument Y d) :
    ((paddedGate I).val)ᴴ * paddedOutput I = paddedInput I := by
  let J := InstrumentDilation.embed I
  change (paddedMatrix J)ᴴ * paddedOutput I = paddedInput I
  have forward : paddedMatrix J * paddedInput I = paddedOutput I := paddedGate_initialized I
  rw [← forward, ← Matrix.mul_assoc, paddedMatrix_gram J (InstrumentDilation.embed_isometry I),
    Matrix.one_mul]

/-- Read the public label in the padded output and discard the private
record. The selection sums matching Kraus records, including zero-rank labels. -/
def paddedRecover (I : Instrument Y d) (y : Y)
    (ρ : JointOperator (d + d * InstrumentDilation.workspace I) r) : JointOperator d r :=
  ∑ j : Fin (I.rank y),
    let row (p : Fin d × Fin r) : Fin (d + d * InstrumentDilation.workspace I) × Fin r :=
      (finSumFinEquiv (.inr (InstrumentDilation.coordinate I (p.1, some ⟨y,j⟩))), p.2)
    ρ.submatrix row row

theorem paddedRecover_gate (I : Instrument Y d) (y : Y) (ρ : JointOperator d r) :
    paddedRecover I y
      (let J := ((paddedGate I).val * paddedInput I) ⊗ₖ (1 : Operator r)
       J * ρ * Jᴴ) = I.branch y ρ := by
  rw [paddedGate_initialized, ← InstrumentDilation.recover_apply]
  unfold paddedRecover InstrumentDilation.recover InstrumentDilation.apply
  apply Finset.sum_congr rfl
  intro j _
  let row (p : Fin d × Fin r) := (InstrumentDilation.coordinate I (p.1,some ⟨y,j⟩),p.2)
  let up (p : Fin (d * InstrumentDilation.workspace I) × Fin r) :
      Fin (d + d * InstrumentDilation.workspace I) × Fin r :=
    (finSumFinEquiv (.inr p.1),p.2)
  let F := paddedOutput I ⊗ₖ (1 : Operator r)
  let J := InstrumentDilation.embed I ⊗ₖ (1 : Operator r)
  have h (p) (q : Fin d × Fin r) : F (up p) q = J p q := by
    obtain ⟨i,k⟩ := p
    obtain ⟨u,v⟩ := q
    simp only [F, J, up, Matrix.kronecker_apply, paddedOutput, Equiv.symm_apply_apply]
  change (F * ρ * Fᴴ).submatrix (up ∘ row) (up ∘ row) = (J * ρ * Jᴴ).submatrix row row
  ext a b : 1
  simp only [Matrix.submatrix_apply, Function.comp_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, h]

theorem Plan.recover_lookahead_eq_liveProbe (P : Plan Ω E A d) (W : ℕ) [NeZero W]
    (z : Outcome Ω E A W) (ρ : JointOperator d r) :
    InstrumentDilation.recover (P.lookahead W) z (InstrumentDilation.apply (P.lookahead W) ρ) =
      (P.liveProbe W).branch z ρ :=
  (InstrumentDilation.recover_apply _ _ _).trans (P.liveProbe_branch_eq_lookahead W z ρ).symm

end Coherent

section Gates

private def linearGate (M : Operator d) (isometry : Mᴴ * M = 1) : Instrument Unit d where
  rank _ := 1
  kraus _ _ := M
  complete := by simpa only [Fintype.sum_unique] using isometry

private theorem linearGate_branch (M : Operator d) (isometry : Mᴴ * M = 1)
    (ρ : JointOperator d r) :
    (linearGate M isometry).branch () ρ =
      let U := M ⊗ₖ (1 : Operator r)
      U * ρ * Uᴴ := by
  change (∑ _ : Fin 1, (M ⊗ₖ (1 : Operator r)) * ρ * (M ⊗ₖ (1 : Operator r))ᴴ) = _
  rw [Fintype.sum_unique]

/-- The physical trial gate as a channel on the retained workspace. -/
def applyGate (U : Matrix.unitaryGroup (Fin d) ℂ) : Instrument Unit d :=
  linearGate U (Matrix.mem_unitaryGroup_iff'.mp U.property)

/-- Reverse only the retained trial workspace. The saved estimate and
outcome labels are projected by the enclosing instrument. -/
def reverseGate (U : Matrix.unitaryGroup (Fin d) ℂ) : Instrument Unit d :=
  linearGate (U : Operator d)ᴴ (by
    rw [Matrix.conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp U.property)

theorem reverse_applyGate (U : Matrix.unitaryGroup (Fin d) ℂ) (ρ : JointOperator d r) :
    (reverseGate U).branch () ((applyGate U).branch () ρ) = ρ := by
  simp only [reverseGate, applyGate, linearGate_branch]
  let V := (U : Operator d) ⊗ₖ (1 : Operator r)
  have adj : (U : Operator d)ᴴ ⊗ₖ (1 : Operator r) = Vᴴ := by
    dsimp only [V]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  have gram : (U : Operator d)ᴴ * (U : Operator d) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.property
  have iso : Vᴴ * V = 1 := by
    rw [← adj]
    dsimp only [V]
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, gram, Matrix.one_kronecker_one]
  rw [adj, Matrix.conjTranspose_conjTranspose]
  change Vᴴ * (V * ρ * Vᴴ) * V = ρ
  calc
    _ = (Vᴴ * V) * ρ * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
    _ = ρ := by rw [iso, Matrix.one_mul, Matrix.mul_one]

/-- Restore the prepared trial state after a pullback measurement. This
exposes the witness registers at the terminal slot, with the same outcome. -/
def preparedRead {Y : Type} [Fintype Y] (U : Matrix.unitaryGroup (Fin d) ℂ)
    (pullback : Instrument Y d) : Instrument Y d :=
  keepLabel pullback fun _ => applyGate U

theorem preparedRead_branch {Y : Type} [Fintype Y] (U : Matrix.unitaryGroup (Fin d) ℂ)
    (pullback : Instrument Y d) (y : Y) (ρ : JointOperator d r) :
    (preparedRead U pullback).branch y ρ = (applyGate U).branch () (pullback.branch y ρ) :=
  keepLabel_at _ _ _ _

theorem preparedRead_trace {Y : Type} [Fintype Y] (U : Matrix.unitaryGroup (Fin d) ℂ)
    (pullback : Instrument Y d) (y : Y) (ρ : JointOperator d r) :
    ((preparedRead U pullback).branch y ρ).trace = (pullback.branch y ρ).trace := by
  rw [preparedRead_branch, trace_unit]

end Gates

section BasisTrials

variable {B : Type} [Fintype B] [DecidableEq A] [DecidableEq B]

/-- The terminal readout shares the prepared trial unitary. The fine label
can include a source witness, and never controls a prior repair. -/
def fineBasisTrial (U : Ω → Matrix.unitaryGroup (Fin d) ℂ)
    (read : Ω → Fin d → Option B) (ω : Ω) : Instrument (Option B) d :=
  preparedRead (U ω) (GroupedRepair.measure (U ω) (read ω))

def Plan.ofBasisTrials (root : Instrument Ω d) (estimate : Ω → Instrument E d)
    (U : Ω → Matrix.unitaryGroup (Fin d) ℂ) (read : Ω → Fin d → Option B)
    (coarse : Option B → Option A) (repair : Ω → E → Option A → Instrument Unit d) :
    Plan Ω E A d where
  root := root
  estimate := estimate
  trial ω := preparedRead (U ω) (GroupedRepair.measure (U ω) (coarse ∘ read ω))
  reverse ω _ := reverseGate (U ω)
  repair := repair

omit [Fintype B] [DecidableEq B] in
theorem Plan.ofBasisTrials_cycle (root : Instrument Ω d) (estimate : Ω → Instrument E d)
    (U : Ω → Matrix.unitaryGroup (Fin d) ℂ) (read : Ω → Fin d → Option B)
    (coarse : Option B → Option A) (repair : Ω → E → Option A → Instrument Unit d)
    (ω : Ω) (e : E) (a : Option A) (ρ : JointOperator d r) :
    ((Plan.ofBasisTrials root estimate U read coarse repair).cycle ω).branch (e,a) ρ =
      (repair ω e a).branch () ((GroupedRepair.measure (U ω) (coarse ∘ read ω)).branch a
        ((estimate ω).branch e ρ)) := by
  rw [Plan.cycle_branch, Plan.terminal_branch]
  simp only [Plan.ofBasisTrials, preparedRead_branch, reverse_applyGate]

theorem Plan.ofBasisTrials_trial_trace (root : Instrument Ω d) (estimate : Ω → Instrument E d)
    (U : Ω → Matrix.unitaryGroup (Fin d) ℂ) (read : Ω → Fin d → Option B)
    (coarse : Option B → Option A) (repair : Ω → E → Option A → Instrument Unit d)
    (ω : Ω) (a : Option A) (ρ : JointOperator d r) :
    (((Plan.ofBasisTrials root estimate U read coarse repair).trial ω).branch a ρ).trace =
      ∑ b, if coarse b = a then ((fineBasisTrial U read ω).branch b ρ).trace else 0 := by
  simp only [Plan.ofBasisTrials, fineBasisTrial, preparedRead_trace]
  exact GroupedRepair.fiber_trace (U ω) (read ω) coarse a ρ

end BasisTrials
end
end OwfCommit.RecorderInstrument
