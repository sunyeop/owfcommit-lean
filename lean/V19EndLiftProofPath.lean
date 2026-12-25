import V19EndLiftProofLayout

/-! The lift keeps both tested sectors and all columns of each reflection.
No initialization hypothesis is needed on the retained workspace. -/
namespace OwfCommit.V19EndLiftProof
open ClassicalInteraction Matrix NativeSenderOpening ProverInstruments V19HeavyWorkspaceSender
open V19UniformCollisionReadout V19PhysicalReadout V19PublicKey V19EndProofEffects
open V19HeavyParentInstrument V19PropagateProof V19ResponderProofEmbed
open V19HeavyWorkspaceReflection V19InstrumentReflection V19ReadInstrument
open V19NativeTrial (phaseProduct)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) {w : ℕ} (memory : Layout C.memory w) (opening : Layout C.output w)
  (blank : Fin w) (R : PublicStop.Rule) (n : ℕ)
  (i : Fin ((V19Grid.schedule I.wire f).copies.count n)) (L : Implementation C)
  (negate : Bool) (positive : 1 ≤ n)

local notation "A" => V19Grid.schedule I.wire f
local notation "P" => R.protocol (A).copies.protocol
local notation "C₊" => circuit C memory opening blank
local notation "L₊" => implementation C memory opening blank L
local notation "up" => enlarge I f C memory opening blank R n
local notation "row₊" => enlargeRow I f C memory opening blank R n i

open private OwfCommit.V19UniformCollisionReadout.keep
  OwfCommit.V19UniformCollisionReadout.rotated
  OwfCommit.V19UniformCollisionReadout.selected
  OwfCommit.V19UniformCollisionReadout.initializedGate
  OwfCommit.V19UniformCollisionReadout.verify
  OwfCommit.V19UniformCollisionReadout.sector from V19UniformCollisionReadout

local notation "J[" p "]" => C.distinguish (p).transcript (p).control
local notation "wide[" p "]" => expanded opening (InstrumentDilation.workspace (J[p]))
local notation "G[" p "]" => gates (J[p]) (L.implement (p).transcript (p).control) (!negate)
local notation "G₊[" p "]" => gates ((C₊).distinguish (p).transcript (p).control)
    ((L₊).implement (p).transcript (p).control) (!negate)

theorem sector_extend (p : Position C P n)
    (D : V19OpeningReadout.Row A R n i (localTest C P n p)) (b : Bool) :
    OwfCommit.V19UniformCollisionReadout.sector (row₊ p D) G₊[p] b =
      (wide[p]).extend wide[p] (OwfCommit.V19UniformCollisionReadout.sector D G[p] b) :=
  system_select opening _ (D.pick b) ((row₊ p D).pick b)
    (pick I f C memory opening blank R n i p D b)

theorem selected_extend (p : Position C P n)
    (D : V19OpeningReadout.Row A R n i (localTest C P n p)) (b : Bool) :
    OwfCommit.V19UniformCollisionReadout.selected (row₊ p D) G₊[p] b =
      opening.extend wide[p] (OwfCommit.V19UniformCollisionReadout.selected D G[p] b) := by
  have verified : OwfCommit.V19UniformCollisionReadout.verify (row₊ p D) =
      opening.extend opening (OwfCommit.V19UniformCollisionReadout.verify D) :=
    (selection_layout opening D.accepted).symm
  have initialized : (G₊[p]).init = opening.extend wide[p] (G[p]).init :=
    (initialized_layout opening (InstrumentDilation.blank (J[p]))).symm
  have phase :
      phaseProduct ((A).copies.honestOpening.shareLabels (localTest C₊ P n (up p)) n)
        (row₊ p D).shareIndex.val =
      opening.extend opening
        (phaseProduct ((A).copies.honestOpening.shareLabels (localTest C P n p) n) D.shareIndex.val) := by
    rw [labels I f C memory opening blank R n p]
    exact phase_extend opening _ D.shareIndex.val
  unfold OwfCommit.V19UniformCollisionReadout.selected OwfCommit.V19UniformCollisionReadout.initializedGate
  rw [sector_extend I f C memory opening blank R n i L negate p D,
    verified,initialized,phase,← Layout.extend_mul,← Layout.extend_mul,← Layout.extend_mul]

theorem path_extend (p : Position C P n)
    (D : V19OpeningReadout.Row A R n i (localTest C P n p)) (target b : Bool) :
    pathMatrix (row₊ p D) G₊[p] target b =
      opening.extend wide[p] (pathMatrix D G[p] target b) := by
  have reflected : V19PhysicalReadout.reflect G₊[p] =
      (wide[p]).extend wide[p] (V19PhysicalReadout.reflect G[p]) :=
    (reflect_layout opening (J[p]) (L.implement p.transcript p.control) (!negate)).symm
  unfold pathMatrix OwfCommit.V19UniformCollisionReadout.keep OwfCommit.V19UniformCollisionReadout.rotated
  by_cases e : b = target
  · simp only [e,ite_true]
    rw [sector_extend I f C memory opening blank R n i L negate p D,reflected,
      selected_extend I f C memory opening blank R n i L negate p D,
      ← Layout.extend_mul,← Layout.extend_mul]
  · simp only [ite_eq_right e,Matrix.one_mul]
    exact selected_extend I f C memory opening blank R n i L negate p D b

theorem row_extend (p : Position C P n)
    (D : V19OpeningReadout.Row A R n i (localTest C P n p))
    (a : Bits (F.width n)) (small : Fin C.memory) (large : Fin memory.dim)
    (test : Option (Bits (F.width n)) → Bool) (failure : test none = false) :
    pull (rowCode (row₊ p D) G₊[p] positive a ((C₊).prepare p.transcript p.control) large) (obs test) =
    memory.extend memory (pull (rowCode D G[p] positive a (C.prepare p.transcript p.control) small) (obs test)) := by
  rw [row _ _ _ _ _ _ test failure,row _ _ _ _ _ _ test failure,← channel_pull memory opening]
  apply congrArg (channel memory opening (C.prepare p.transcript p.control)).pullback
  rw [Layout.extend_sum]
  apply Finset.sum_congr rfl
  intro b _
  have eq := system_select opening (InstrumentDilation.workspace (J[p]))
    (test ∘ answerOf D positive) (test ∘ answerOf (row₊ p D) positive) (fun _ => rfl)
  rw [path_extend I f C memory opening blank R n i L negate p D,Layout.extend_adj]
  simp only [Function.comp_assoc] at eq
  rw [eq,← Layout.extend_mul,← Layout.extend_mul]
  rfl

end
end OwfCommit.V19EndLiftProof
