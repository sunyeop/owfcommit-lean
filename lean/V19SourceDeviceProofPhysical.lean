import V19EndProofPhysical
import V19HeavyWitnessInstrument
import V19MotionProofPull

/-! Observable of the native reflected read retaining both the share
and the system coordinate. -/
namespace OwfCommit.V19SourceDeviceProof
open V19EndProofPhysical (project move)
open V19MotionProof (ipull ipull_readout)
open V19HeavyWitnessInstrument (fine)
open V19SecondReadout
open private OwfCommit.V19HeavyWitnessInstrument.fine_effect
  OwfCommit.V19HeavyWitnessInstrument.gram
  OwfCommit.V19HeavyWitnessInstrument.projectCoordinate from V19HeavyWitnessInstrument
open private OwfCommit.V19ReadInstrument.gram from V19ReadInstrument
open ClassicalInteraction Matrix V19UniformCollisionReadout
open V19ReadInstrument V19PhysicalReadout V19PublicKey
open V19HeavyParentInstrument V19PropagateProof V19ResponderProofEmbed
open V19EndProofEffects V19EndProofDilation
open EdgeDephasing (selectionProjector)
open TwoPhaseCommitment
open V19NativeTrial (phaseProduct)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option allowUnsafeReducibility true in
attribute [local reducible] V19InstrumentReflection.gates


local notation "ins" => ProverResponseLaw.insert

theorem coordinate_eq {d e : ℕ} (K : Matrix (Fin e) (Fin d) ℂ) (z : Fin e) :
    OwfCommit.V19HeavyWitnessInstrument.projectCoordinate K z =
      Matrix.diagonal (fun k : Fin e => if k = z then (1 : ℂ) else 0) * K := by
  ext i j : 1
  simp [Matrix.diagonal_mul,OwfCommit.V19HeavyWitnessInstrument.projectCoordinate,ite_mul]

variable {A : Schedule} {R : PublicStop.Rule} {n : ℕ}
    {i : Fin (A.copies.count n)} {T : OpeningTest}
    (D : V19SecondReadout.Row A R n i T)

theorem fine_row {m : ℕ} {Y : Type} [Fintype Y] (B : Dilation T.dim)
    (pre : OutputChannel.Channel m T.dim) (blank : Fin m)
    (post : Option (Bool × Fin (Row.space B)) → Y)
    (test : Y → Bool) (failure : test (post none) = false) :
    ipull (RecorderMarginals.readout (((fine D B).afterChannel pre).asInstrument blank) post)
      (obs test) =
      pre.pullback (∑ b : Bool,
        (V19NativeTrial.terminalGate D B b)ᴴ *
          selectionProjector (fun j => test (post (some (b,j)))) *
          V19NativeTrial.terminalGate D B b) := by
  rw [ipull_readout]
  let V := (fine D B).afterChannel pre
  have eq : ipull (V.asInstrument blank) (obs test ∘ post) =
      ∑ y, if test (post y) then V.effect y else 0 := by
    apply Finset.sum_congr rfl
    intro y _
    cases h : test (post y)
    · simp [obs,h]
    · simpa only [Function.comp_apply,obs,h,ite_true,Matrix.mul_one] using V.asInstrument_effect blank y
  change ipull (V.asInstrument blank) (obs test ∘ post) = _
  rw [eq,factors pre (fine D B) (fun y => test (post y))]
  apply congrArg pre.pullback
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  simp only [failure,Bool.false_eq_true,ite_false,zero_add,
    OwfCommit.V19HeavyWitnessInstrument.fine_effect,coordinate_eq]
  exact Finset.sum_congr rfl (fun b _ =>
    coordinates (V19NativeTrial.terminalGate D B b) (fun j => test (post (some (b,j)))))

variable {G H : SimulatorCost.GateSet} (W : V19GateOpening.Read G H T.dim)
    (z : Fin W.word.workspace) (flag : Bool)

local notation "B₀" => V19InstrumentReflection.gates W.actual (realize W z) flag
local notation "J₀" => entry W z

def pairStart (b : Bool) := selectionProjector (D.pick b) *
  (phaseProduct (A.copies.honestOpening.shareLabels T n) D.shareIndex.val *
    selectionProjector D.accepted)

def pairMatrix (b : Bool) := selectionProjector (D.pick (!b) ∘ system) *
    (((runWord W).valᴴ * physicalPhase W flag * (runWord W).val) *
      (ins W.word.blank * pairStart D b))

theorem gate_pair (zero : ∀ j, W.word.blank j = finProdFinEquiv (j,z)) (b : Bool) :
    V19NativeTrial.terminalGate D B₀ b = ins J₀ * pairMatrix D W flag b := by
  have zeroEntry : (B₀).init = ins J₀ * ins W.word.blank := (enter W z zero).symm
  have pull (v : Bool) : (D.pick v ∘ Row.system B₀) ∘ J₀ = D.pick v ∘ system := by
    funext j
    change D.pick v (system ((entry W z) j)) = _
    simp only [Function.comp_apply,system_entry]
  have in0 : (D.pick b ∘ system) ∘ W.word.blank = D.pick b := by
    funext j
    simp only [Function.comp_apply,zero,system,Equiv.symm_apply_apply]
  rw [V19NativeTrial.terminalGate,Row.transitionGate,Row.sector,Row.sector,zeroEntry]
  have sec : selectionProjector (D.pick b ∘ Row.system B₀) * (ins J₀ * ins W.word.blank) =
      ins J₀ * (ins W.word.blank * selectionProjector (D.pick b)) := by
    rw [← Matrix.mul_assoc,move,pull,Matrix.mul_assoc,move,in0]
  rw [Matrix.mul_assoc _ (selectionProjector _) _,sec,Matrix.mul_assoc _ (Row.reflection _) _,
    ← Matrix.mul_assoc (Row.reflection _) _ _,Row.reflection,
    V19EndProofDilation.reflection W z flag,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc (selectionProjector _) (ins J₀),move,pull]
  simp only [pairMatrix,pairStart,Matrix.mul_assoc]

end
end OwfCommit.V19SourceDeviceProof
