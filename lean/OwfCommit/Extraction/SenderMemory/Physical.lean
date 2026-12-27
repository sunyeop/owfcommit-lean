import OwfCommit.Extraction.SenderMemory.Effects

/-! Collapse the formal Kraus coordinates to the native word space using
the invariant subspace of the physical reflection. -/
namespace OwfCommit.SenderMemoryPhysical

open ClassicalInteraction Matrix UniformCollisionReadout
open OpeningReadout ReadInstrument PhysicalReadout PublicHashKey
open HeavyParentInstrument EffectBound ResponseSamplerEmbed
open SenderMemoryEffects SenderMemoryDilation
open EdgeDephasing (selectionProjector)
open TwoPhaseCommitment
open ContinuationTrial (phaseProduct)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option allowUnsafeReducibility true in
attribute [local reducible] InstrumentReflection.gates

open private OwfCommit.UniformCollisionReadout.initializedGate
  OwfCommit.UniformCollisionReadout.selected
  OwfCommit.UniformCollisionReadout.verify
  OwfCommit.UniformCollisionReadout.sector
  OwfCommit.UniformCollisionReadout.keep
  OwfCommit.UniformCollisionReadout.rotated from OwfCommit.Binding.Reduction.UniformCollisionReadout
open private OwfCommit.ProverResponseLaw.insert_isometry from OwfCommit.Arguments.Graph.ProverResponseLaw

local notation "ins" => ProverResponseLaw.insert

theorem move {d m : ℕ} (e : Fin d ↪ Fin m) (p : Fin m → Bool) :
    selectionProjector p * ins e = ins e * selectionProjector (p ∘ e) := by
  ext i j : 1
  rw [selectionProjector,selectionProjector,diagonal_mul,mul_diagonal]
  by_cases h : i = e j
  · subst i
    simp [ProverResponseLaw.insert]
  · simp [ProverResponseLaw.insert,h]

theorem project {d m r : ℕ} (e : Fin d ↪ Fin m) (p : Fin m → Bool)
    (X : Matrix (Fin d) (Fin r) ℂ) :
    (ins e * X)ᴴ * selectionProjector p * (ins e * X) =
    Xᴴ * selectionProjector (p ∘ e) * X := by
  rw [Matrix.conjTranspose_mul,Matrix.mul_assoc _ _ (ins e * X),← Matrix.mul_assoc _ (ins e) X,
    move,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc Xᴴ (ins e)ᴴ,
    OwfCommit.ProverResponseLaw.insert_isometry,Matrix.mul_one]

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {R : PublicStop.Rule} {n : ℕ}
variable {i : Fin ((ProtocolGrid.schedule I.wire f).copies.count n)} {T : OpeningTest}
    (D : OpeningReadout.Row (ProtocolGrid.schedule I.wire f) R n i T)
    {G H : SimulatorCost.GateSet} (W : GateOpening.Read G H T.dim)
    (z : Fin W.word.workspace) (flag : Bool)

local notation "B" => InstrumentReflection.gates W.actual (realize W z) flag
local notation "J" => entry W z

def phase := phaseProduct ((ProtocolGrid.schedule I.wire f).copies.honestOpening.shareLabels T n) D.shareIndex.val

def start (b : Bool) := selectionProjector (D.pick b) * (phase D * selectionProjector D.accepted)

def rotatedNative (t b : Bool) :=
  let X := ins W.word.blank * start D b
  if b = t then
    ((runWord W).valᴴ * physicalPhase W flag * (runWord W).val) * X
  else X

def keepNative (t b : Bool) : Operator (T.dim * W.word.workspace) :=
  if b = t then selectionProjector (D.pick (!b) ∘ system) else 1

def matrix (t b : Bool) := keepNative D W t b * rotatedNative D W flag t b

variable (zero : ∀ j, W.word.blank j = finProdFinEquiv (j,z))

include zero in
theorem start_eq (b : Bool) :
    OwfCommit.UniformCollisionReadout.selected D B b =
      ins J * (ins W.word.blank * start D b) := by
  have zeroEntry : (B).init = ins J * ins W.word.blank := (enter W z zero).symm
  have pull : (D.pick b ∘ system) ∘ J = D.pick b ∘ system := by
    funext j
    simp only [Function.comp_apply,system_entry]
  have in0 : (D.pick b ∘ system) ∘ W.word.blank = D.pick b := by
    funext j
    simp only [Function.comp_apply,zero,system,Equiv.symm_apply_apply]
  rw [OwfCommit.UniformCollisionReadout.selected,
    OwfCommit.UniformCollisionReadout.initializedGate,
    OwfCommit.UniformCollisionReadout.sector,zeroEntry]
  simp only [← Matrix.mul_assoc]
  rw [move,pull, Matrix.mul_assoc (ins J), move,in0]
  simp only [start,phase,OwfCommit.UniformCollisionReadout.verify,Matrix.mul_assoc]

include zero in
theorem rotated_eq (t b : Bool) :
    OwfCommit.UniformCollisionReadout.rotated D B t b =
      ins J * rotatedNative D W flag t b := by
  rw [OwfCommit.UniformCollisionReadout.rotated, rotatedNative, start_eq D W z flag zero]
  by_cases h : b = t
  · simp only [ite_eq_left h,← Matrix.mul_assoc]
    rw [SenderMemoryDilation.reflection W z flag]
    simp only [Matrix.mul_assoc]
  · simp only [ite_eq_right h]

include zero in
theorem path_eq (t b : Bool) :
    pathMatrix D B t b = ins J * matrix D W flag t b := by
  rw [pathMatrix,rotated_eq D W z flag zero, matrix,← Matrix.mul_assoc,← Matrix.mul_assoc]
  congr 1
  unfold OwfCommit.UniformCollisionReadout.keep keepNative
  by_cases h : b = t
  · simp only [ite_eq_left h,OwfCommit.UniformCollisionReadout.sector,move]
    have pull : (D.pick (!b) ∘ system) ∘ J = D.pick (!b) ∘ system := by
      funext j
      simp only [Function.comp_apply,system_entry]
    rw [pull]
  · simp [h]

include zero in
theorem physical {m : ℕ} (positive : 1 ≤ n) (a : Bits (F.width n))
    (pre : OutputChannel.Channel m T.dim) (blank : Fin m)
    (test : Option (Bits (F.width n)) → Bool) (failure : test none = false) :
    pull (rowCode D B positive a pre blank) (obs test) =
      pre.pullback (∑ b : Bool,
        (matrix D W flag (chosen D positive a) b)ᴴ *
          selectionProjector (test ∘ answerOf D positive ∘ system) *
          matrix D W flag (chosen D positive a) b) := by
  rw [row D B positive a pre blank test failure]
  apply congrArg pre.pullback
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [path_eq D W z flag zero,project]
  have same : (test ∘ answerOf D positive ∘ system) ∘ J =
      test ∘ answerOf D positive ∘ system := by
    funext j
    simp only [Function.comp_apply,system_entry]
  rw [same]

end
end OwfCommit.SenderMemoryPhysical
