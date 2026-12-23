import V19CHVRegisteredStartup

/-! Reduce the native scheduled sender through its retained source and
root banks. The reduction preserves the report and the sender's posterior. -/
namespace OwfCommit.V19CHVStartupRoutingNative

open ClassicalInteraction Matrix NativeSenderOpening ProverInstruments V19PublicKey
open V19HeavyWorkspaceSender SourceRootReadout
open scoped Classical

noncomputable section
set_option maxRecDepth 1800

open private OwfCommit.V19CHVRegisteredStartup.scheduled
  OwfCommit.V19CHVRegisteredStartup.sourceAnchor OwfCommit.V19CHVRegisteredStartup.sourceSlots
  OwfCommit.V19CHVRegisteredStartup.rootBank OwfCommit.V19CHVRegisteredStartup.sourceBank
  from V19CHVRegisteredStartup
open private OwfCommit.V19FreshRootSetup.slots from V19FreshRootSetup
open private OwfCommit.V19HeavyWorkspaceSender.Layout.embed from V19HeavyWorkspaceSender
open private OwfCommit.V19HeavyHistoryWorkspace.initialCoord
  OwfCommit.V19HeavyHistoryWorkspace.initialEmbed from V19HeavyHistoryWorkspace

private theorem extend_embed {m w : ℕ} (L : Layout m w) (blank : Fin w) (K : Operator m) :
    L.extend L K * OwfCommit.V19HeavyWorkspaceSender.Layout.embed L blank =
      OwfCommit.V19HeavyWorkspaceSender.Layout.embed L blank * K := by
  ext p a : 1
  obtain ⟨⟨i,s⟩,rfl⟩ := L.coordinates.symm.surjective p
  rw [Matrix.mul_apply, Finset.sum_eq_single (L.coordinates.symm (a,blank)),
    Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [L.extend_entry]
    by_cases h : s = blank <;> simp [OwfCommit.V19HeavyWorkspaceSender.Layout.embed,h]
  · intro j _ ne
    have off : L.coordinates.symm (i,s) ≠ L.coordinates.symm (j,blank) := fun eq =>
      ne (congrArg Prod.fst (L.coordinates.symm.injective eq)).symm
    simp [OwfCommit.V19HeavyWorkspaceSender.Layout.embed,off]
  · simp
  · intro q _ ne
    simp [OwfCommit.V19HeavyWorkspaceSender.Layout.embed,ne]
  · simp

private theorem branch_embed {Y : Type} [Fintype Y] {m w : ℕ} (L : Layout m w)
    (blank : Fin w) (J : Instrument Y m) (a : Y) (ρ : Operator m) :
    let E := OwfCommit.V19HeavyWorkspaceSender.Layout.embed L blank
    branchOperator (instrument L J) a (E * ρ * Eᴴ) = E * branchOperator J a ρ * Eᴴ := by
  let E := OwfCommit.V19HeavyWorkspaceSender.Layout.embed L blank
  change (∑ j : Fin (J.rank a), L.extend L (J.kraus a j) * (E * ρ * Eᴴ) *
    (L.extend L (J.kraus a j))ᴴ) = E * (∑ j : Fin (J.rank a), J.kraus a j * ρ * (J.kraus a j)ᴴ) * Eᴴ
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  let K := J.kraus a j
  calc
    _ = (L.extend L K * E) * ρ * (L.extend L K * E)ᴴ := by
      simp only [K,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = (E * K) * ρ * (E * K)ᴴ := by rw [extend_embed]
    _ = _ := by simp only [K,Matrix.conjTranspose_mul,Matrix.mul_assoc]

private theorem double_branch_embed {Y : Type} [Fintype Y] {m r s : ℕ} (root : Layout m r)
    (source : Layout root.dim s) (br : Fin r) (bs : Fin s) (J : Instrument Y m) (a : Y)
    (ρ : Operator m) :
    let Er := OwfCommit.V19HeavyWorkspaceSender.Layout.embed root br
    let Es := OwfCommit.V19HeavyWorkspaceSender.Layout.embed source bs
    branchOperator (instrument source (instrument root J)) a (Es * (Er * ρ * Erᴴ) * Esᴴ) =
      (Es * Er) * branchOperator J a ρ * (Es * Er)ᴴ := by
  dsimp only
  rw [branch_embed source bs, branch_embed root br]
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]

private theorem retained_embed {Y : Type} [Fintype Y] {m : ℕ} (J : Instrument Y m)
    (W r : ℕ) (reference : Fin r) :
    OwfCommit.V19HeavyWorkspaceSender.Layout.embed (retainedLayout J W r)
      (retainedBlank J W r reference) =
      OwfCommit.V19HeavyHistoryWorkspace.initialEmbed J W r reference := by
  have coord (a : Fin m) :
      (retainedLayout J W r).coordinates.symm (a,retainedBlank J W r reference) =
        OwfCommit.V19HeavyHistoryWorkspace.initialCoord J W r reference a := by
    apply (retainedLayout J W r).coordinates.injective
    rw [Equiv.apply_symm_apply]
    let pack := Fintype.equivFin (V19RetainedWorkspace.Register J W r)
    change (a,retainedBlank J W r reference) =
      (Equiv.prodCongr (Equiv.refl (Fin m))
        (Fintype.equivFin ((Fin W → V19RetainedWorkspace.Work J) × Fin r)))
        (pack.symm (pack (a,fun _ => InstrumentDilation.blank J,reference)))
    rw [Equiv.symm_apply_apply]
    rfl
  unfold OwfCommit.V19HeavyWorkspaceSender.Layout.embed OwfCommit.V19HeavyHistoryWorkspace.initialEmbed
  apply congrArg (Matrix.of : (Fin (V19RetainedWorkspace.dim J W r) → Fin m → ℂ) → _)
  funext p a
  rw [coord a]
  by_cases h : p = OwfCommit.V19HeavyHistoryWorkspace.initialCoord J W r reference a
  · simp [h]; rfl
  · simp [h]; exact h

private theorem double_run {A : Type} {m r s : ℕ} (root : Layout m r)
    (source : Layout root.dim s) (action₀ : Action A m) (ρ : State source.dim) :
    ((action source (action root action₀)).run ρ).map
      (Option.map fun (p,c,σ) => (p,c,root.reducedState (source.reducedState σ))) =
      action₀.run (root.reducedState (source.reducedState ρ)) := by
  rw [← action_run root action₀ (source.reducedState ρ),
    ← action_run source (action root action₀) ρ, PMF.map_comp]
  refine congrArg (fun g => ((action source (action root action₀)).run ρ).map g) ?_
  funext out
  cases out <;> rfl

private theorem double_branch {A : Type} {m r s : ℕ} (root : Layout m r)
    (source : Layout root.dim s) (action₀ : Action A m) (ρ : State source.dim)
    (a : Fin action₀.outcomes) :
    root.reduce (source.reduce ((action source (action root action₀)).branch ρ a)) =
      action₀.branch (root.reducedState (source.reducedState ρ)) a := by
  change root.reduce (source.reduce
    (branchOperator (instrument source (instrument root action₀.instrument)) a ρ.density)) = _
  rw [reduce_branch,reduce_branch]
  rfl

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {normal : (V19Grid.schedule I.wire f).normal n = true} {sign : Bool} {k : ℕ}
variable (B : V19RootScheduledSetup.Parameters I f n normal sign k) (b : ℕ)

local notation "X" => OwfCommit.V19CHVRegisteredStartup.scheduled B b
local notation "rootWidth" => OwfCommit.V19FreshRootSetup.slots I f n k
local notation "anchor" => OwfCommit.V19CHVRegisteredStartup.sourceAnchor X
local notation "sourceWidth" => OwfCommit.V19CHVRegisteredStartup.sourceSlots I f n k
local notation "rootEmbed" => OwfCommit.V19CHVRegisteredStartup.rootBank B b
local notation "sourceEmbed" => OwfCommit.V19CHVRegisteredStartup.sourceBank X

/-- The root bank uses the same coordinate order as the installed recorder. -/
abbrev rootLayout := retainedLayout (B.trial none) rootWidth B.rootRef

/-- The source bank is retained outside the root bank. -/
abbrev sourceLayout := retainedLayout anchor sourceWidth (X).ref

/-- Exactly the two blank-bank embeddings used by the registered startup vector. -/
def startupEmbedding : RewindCircuit.Rect B.circuit.memory (X).recorder.circuit.memory :=
  sourceEmbed * rootEmbed

def initializedBranch (ρ : Operator B.circuit.memory) : Operator (X).recorder.circuit.memory :=
  startupEmbedding B b * ρ * (startupEmbedding B b)ᴴ

/-- Remove just the retained banks, leaving the original sender's state. -/
def reduceState (ρ : State (X).recorder.circuit.memory) : State B.circuit.memory :=
  (rootLayout B).reducedState ((sourceLayout B b).reducedState ρ)

theorem initial_reduce :
    reduceState B b (X).recorder.circuit.initial = B.circuit.initial := by
  let root := rootLayout B
  let source := sourceLayout B b
  let rootBlank := retainedBlank (B.trial none) rootWidth B.rootRef B.rootReference
  let sourceBlank := retainedBlank anchor sourceWidth (X).ref (X).reference
  have h := source.reducedState_initialized sourceBlank (root.initialized rootBlank B.circuit.initial)
  exact (congrArg root.reducedState h).trans (root.reducedState_initialized rootBlank B.circuit.initial)

/-- The actual sender action in the scheduled CHV recorder extends the
original action through the two identified coordinate orders. -/
theorem send_action (j : ℕ) (t : Transcript) (c : B.circuit.Control) :
    (X).recorder.circuit.send j t c =
      action (sourceLayout B b) (action (rootLayout B) (B.circuit.send j t c)) := rfl

theorem send_branch (j : ℕ) (t : Transcript) (c : B.circuit.Control)
    (ρ : State (X).recorder.circuit.memory) (a : Fin (B.circuit.send j t c).outcomes) :
    (rootLayout B).reduce ((sourceLayout B b).reduce
      (((X).recorder.circuit.send j t c).branch ρ a)) =
      (B.circuit.send j t c).branch (reduceState B b ρ) a :=
  double_branch (rootLayout B) (sourceLayout B b) (B.circuit.send j t c) ρ a

set_option maxHeartbeats 1000000 in
/-- Before tracing either bank, the exact initial branch is the original
sender branch with both banks still in their registered blank state. -/
theorem initial_send_embedded (j : ℕ) (t : Transcript) (c : B.circuit.Control)
    (a : Fin (B.circuit.send j t c).outcomes) :
    ((X).recorder.circuit.send j t c).branch (X).recorder.circuit.initial a =
      initializedBranch B b ((B.circuit.send j t c).branch B.circuit.initial a) := by
  let root := rootLayout B
  let source : Layout root.dim (retainedCount anchor sourceWidth (X).ref) := sourceLayout B b
  let blankRoot := retainedBlank (B.trial none) rootWidth B.rootRef B.rootReference
  let blankSource := retainedBlank anchor sourceWidth (X).ref (X).reference
  let Er := OwfCommit.V19HeavyWorkspaceSender.Layout.embed root blankRoot
  let Es := OwfCommit.V19HeavyWorkspaceSender.Layout.embed source blankSource
  let U := (B.circuit.send j t c).instrument
  have hr : Er = rootEmbed :=
    retained_embed (B.trial none) rootWidth B.rootRef B.rootReference
  have hs : Es = sourceEmbed := retained_embed anchor sourceWidth (X).ref (X).reference
  have embeddings : Es * Er = startupEmbedding B b :=
    congrArg₂ (fun (S : RewindCircuit.Rect root.dim source.dim)
      (R : RewindCircuit.Rect B.circuit.memory root.dim) => S * R) hs hr
  exact (double_branch_embed root source blankRoot blankSource U a B.circuit.initial.density).trans
    (congrArg (fun E => E * branchOperator U a B.circuit.initial.density * Eᴴ) embeddings)

/-- The complete native report law survives the reduction, including the
abort outcome and the posterior attached to a successful message. -/
theorem send_run (j : ℕ) (t : Transcript) (c : B.circuit.Control)
    (ρ : State (X).recorder.circuit.memory) :
    (((X).recorder.circuit.send j t c).run ρ).map
      (Option.map fun (m,ctrl,state) => (m,ctrl,reduceState B b state)) =
      (B.circuit.send j t c).run (reduceState B b ρ) :=
  double_run (rootLayout B) (sourceLayout B b) (B.circuit.send j t c) ρ

theorem initial_send_run (j : ℕ) (t : Transcript) (c : B.circuit.Control) :
    (((X).recorder.circuit.send j t c).run (X).recorder.circuit.initial).map
      (Option.map fun (m,ctrl,state) => (m,ctrl,reduceState B b state)) =
      (B.circuit.send j t c).run B.circuit.initial :=
  (send_run B b j t c (X).recorder.circuit.initial).trans
    (congrArg (B.circuit.send j t c).run (initial_reduce B b))

end
end OwfCommit.V19CHVStartupRoutingNative
