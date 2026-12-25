import V19SourceDeviceProofPhysical

/-! Pull a coordinate decoder back through the physical reflection. -/
namespace OwfCommit.V19SourceDeviceProof
open V19EndProofPhysical (project)
open V19MotionProof (ipull)
open V19HeavyWitnessInstrument (fine)
open V19SecondReadout Matrix V19PhysicalReadout V19EndProofDilation
open V19EndProofEffects (obs)
open EdgeDephasing (selectionProjector)
open TwoPhaseCommitment
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option allowUnsafeReducibility true in
attribute [local reducible] V19InstrumentReflection.gates

variable {A : Schedule} {R : PublicStop.Rule} {n : ℕ}
    {i : Fin (A.copies.count n)} {T : OpeningTest}
    (D : V19SecondReadout.Row A R n i T)

variable {G H : SimulatorCost.GateSet} (W : V19GateOpening.Read G H T.dim)
    (z : Fin W.word.workspace) (flag : Bool)

local notation "B₀" => V19InstrumentReflection.gates W.actual (realize W z) flag
local notation "J₀" => entry W z

theorem observable {m : ℕ} {Y : Type} [Fintype Y]
    (zero : ∀ j, W.word.blank j = finProdFinEquiv (j,z))
    (pre : OutputChannel.Channel m T.dim) (blank : Fin m)
    (post : Bool → Fin T.dim → Option Y)
    (test : Option Y → Bool) (failure : test none = false) :
    ipull (RecorderMarginals.readout (((fine D B₀).afterChannel pre).asInstrument blank)
      (fun x : Option (Bool × Fin (Row.space B₀)) =>
        x.bind fun y => post y.1 (Row.system B₀ y.2))) (obs test) =
      pre.pullback (∑ b : Bool,
        (pairMatrix D W flag b)ᴴ * selectionProjector (test ∘ post b ∘ system) *
          pairMatrix D W flag b) := by
  let label := fun x : Option (Bool × Fin (Row.space B₀)) =>
    x.bind fun y => post y.1 (Row.system B₀ y.2)
  refine (fine_row D B₀ pre blank label test failure).trans ?_
  apply congrArg pre.pullback
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [gate_pair D W z flag zero,project]
  have same : (fun j => test (label (some (b,j)))) ∘ J₀ =
      test ∘ post b ∘ system := by
    funext j
    change test (post b (system ((entry W z) j))) = _
    rw [system_entry]
    rfl
  rw [same]

end
end OwfCommit.V19SourceDeviceProof
