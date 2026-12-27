import OwfCommit.Recording.ParentCircuit.Lift
import OwfCommit.Recording.Controller.Concrete

/-! Specialize the trial to the recorder built from the public sender.
The selected root is traced out before the fresh terminal acts. -/
namespace OwfCommit.ParentCircuitLift

open ClassicalInteraction PublicHashKey
open RecorderControllerConcrete (parameters)
open TrialWireValid (start size)
open SenderMachine (width interpreter)
open RepairOperation (Exact)
open TrialSubspace (Run)
open ParentCircuit (room limit ticks)
open SourceCircuit (Discards)
open WordAlgorithmTrace (record)
open HeavyFreshTrial (Opened)
open TerminalLiftSource (source root bank)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ProtocolGrid.schedule RepairOperation.ipull HeavyFreshTrial.fresh
  CommonPhysicalRoot.masks RootRepairGate.callback RootTerminalEstimate.estimateAt
  PublicModelSchedule.trials FiniteGateCompiler.precision RecorderInstrument.Plan.liveStopped
  TerminalLiftSource.root TerminalLiftSource.trial
open private OwfCommit.PublicModel.positive from OwfCommit.Binding.Reduction.PublicModel

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}
    (A : SenderMachine.Program) (I : Index F) (f : FunctionFamily d) (n : ℕ)
    (h : (ProtocolGrid.schedule I.wire f).normal n = true)
    (i : Fin ((ProtocolGrid.schedule I.wire f).copies.count n))
    (t : Transcript) (c : Message) (k : ℕ) (cap : room A I f n h i ≤ k) (j g : ℕ)
    {Y : Type} {s u : ℕ}
    (S : Transcript → Message → Message → Run Y (size (width A n) j g) k s)
    (Q : Transcript → Message → Message → Run (Opened I f n) (size (width A n) j g) k u)
    (sign : Bool) (a b : ℕ)

local notation "P₀" => PublicTheorem.protocol I.wire f
local notation "G" => parameters I f n h sign a P₀ A
local notation "R₀" => ExchangeGrammar.rule I.wire f
local notation "e₀" => start (p := width A n) rfl j g
local notation "z₀" => ((bank G).coordinates (G).blank).1
local notation "valid₀" => OwfCommit.PublicModel.positive I f h
local notation "sender" => ((G).setup b).sender

local instance : Fintype (sender).Outcome := (sender).finiteOutcome
local instance : Fintype (sender).Estimate := (sender).finiteEstimate

theorem source_exact
    (hs : ∀ w (m v : Message), (record w).length + m.length + v.length ≤ limit A I f n h i t c →
      Discards e₀ (S w m v) (root G b i w m v))
    (hq : ∀ w (m v : Message), (record w).length + m.length + v.length ≤ limit A I f n h i t c →
      Exact e₀ (Q w m v).plan u
        (HeavyFreshTrial.fresh I f (G).circuit R₀ n i h (G).reflects sign valid₀ z₀ w m v)) :
    Exact e₀ (guarded A I f n h i t c k cap j g S Q).plan
      (ticks I f n h i+(s+u)) (source G b i t c) :=
  trial_exact A I f n h i t c k cap j g S Q (G).reflects sign valid₀ z₀ (root G b i) hs hq

end
end OwfCommit.ParentCircuitLift
