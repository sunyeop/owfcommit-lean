import OwfCommit.Recording.EstimatorCircuit.Slot
import OwfCommit.Recording.TrialSubspace.Equivalent
import OwfCommit.Recording.Controller.Concrete




/-! Equality of the compressed binary tests suffices for the entire
estimation instrument, including all decoded post-measurement states.
This is the spectator identity specialized to a one-dimensional bank. -/
namespace OwfCommit.EstimatorCircuit
open ClassicalInteraction Matrix NativeSenderOpening PublicHashKey
open PhysicalReadout (Dilation)
open HeavySourceEstimate (estimator)
open GuessCircuitCompile (Device)
open TrialSubspace
open RepairOperation (ipull Exact)
open CoherentSimulationPad (port zeros)
open TrialWireValid (start)
open HeavyWorkspaceSender (Layout)
open GuessEffect (binaryEffect)
open CommonPhysicalRoot (select)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 230000
attribute [local irreducible] ProtocolGrid.schedule UniformEstimateCutoff.pairs
  FiniteGateCompiler.precision ExchangeGrammar.rule
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false

def singleton (d : ℕ) : Layout d 1 where
  dim := d
  coordinates :=
    { toFun := fun i => (i,0)
      invFun := Prod.fst
      left_inv := fun _ => rfl
      right_inv := fun _ => Prod.ext rfl (Subsingleton.elim _ _) }

theorem singleton_up {d : ℕ} (A : Operator d) : Bank.up (singleton d) A = A := by
  change (singleton d).extend (singleton d) A = A
  ext i j : 1
  simp [singleton,Layout.extend]

theorem same_estimator {d : ℕ} (G H : Dilation d) (pairs : ℕ)
    (equal : G.initᴴ * G.accept * G.init = H.initᴴ * H.accept * H.init) :
    Same (estimator G pairs) (estimator H pairs) := by
  have test : G.initᴴ * G.accept * G.init = Bank.up (singleton d) (H.initᴴ * H.accept * H.init) :=
    equal.trans (singleton_up _).symm
  intro A
  simpa only [singleton_up] using
    StateRecoverySpectator.factors (singleton d) H G test pairs A

section Native

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    {n : ℕ} {h : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {a : ℕ}
    (G : RootScheduledSetup.Parameters I f n h sign a)
    (b : ℕ) (D : Device G.circuit.memory)
    (i : Fin ((ProtocolGrid.schedule I.wire f).copies.count n)) (t : Transcript)
    (mask : Message) (ctrl : G.circuit.Control)

theorem root_same
    (equal : D.dilation.initᴴ * D.dilation.accept * D.dilation.init =
      binaryEffect (C := G.circuit) I f n (ExchangeGrammar.rule I.wire f) sign h
        (HeavyInstalledEstimate.component I f n i) i t mask ctrl)
    (yes : (select I f G.circuit n i t mask ctrl).isSome = true) :
    Same (estimator D.dilation (UniformEstimateCutoff.pairs (G.precision b)))
      (G.estimate b (select I f G.circuit n i t mask ctrl) ()) := by
  unfold select at yes ⊢
  split
  · refine same_estimator D.dilation
      (NativeGuessRepair.nativeDilation (C := G.circuit) I f n
        (ExchangeGrammar.rule I.wire f) sign h (HeavyInstalledEstimate.component I f n i)
        i t mask ctrl) _ ?_
    exact equal.trans (NativeGuessRepair.native_compression (C := G.circuit)
      I f n (ExchangeGrammar.rule I.wire f) sign h (HeavyInstalledEstimate.component I f n i)
      i t mask ctrl).symm
  · rename_i bad
    simp [bad] at yes

end Native

section Physical
attribute [local irreducible] CommonPhysicalRoot.select
open SenderMachine (width memory)
open RecorderControllerConcrete (parameters)

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
    (n : ℕ) (h : (ProtocolGrid.schedule I.wire f).normal n = true) (sign : Bool) (a : ℕ)
    (P : BitProtocol) (A : SenderMachine.Program) (b : ℕ)
    (D : Device (memory A n))

local notation "G" => parameters I f n h sign a P A
local notation "pairs" => UniformEstimateCutoff.pairs ((G).precision b)

variable (i : Fin ((ProtocolGrid.schedule I.wire f).copies.count n)) (t : Transcript)
    (mask : Message) (ctrl : Message)
    (equal : D.dilation.initᴴ * D.dilation.accept * D.dilation.init =
      binaryEffect (C := (parameters I f n h sign a P A).circuit) I f n (ExchangeGrammar.rule I.wire f) sign h
        (HeavyInstalledEstimate.component I f n i) i t mask ctrl)
    (yes : (select I f (parameters I f n h sign a P A).circuit n i t mask ctrl).isSome = true)
    {m j g k : ℕ}

include equal yes

theorem exact_root_program (ok : D.word.bits+4 ≤ m) (time : budget D m ≤ k) :
    Exact (port (p := width A n) rfl (zeros m)) (program D ok time pairs).plan
      (12*(pairs+1)+7) ((G).estimate b (select I f (parameters I f n h sign a P A).circuit n i t mask ctrl) ()) := by
  have law := @root_same d F I f n h sign a G b D i t mask ctrl equal yes
  have H := exact_program D ok time pairs
  rw [← estimateTicks_eq]
  intro E
  exact (H E).trans (law _)

theorem exact_root (ok : D.word.bits+4 ≤ j+2+(g+2)) (time : budget D (j+2+(g+2)) ≤ k) :
    Exact (start (p := width A n) rfl j g) (slot D j g ok time pairs).plan
      (12*(pairs+1)+7) ((G).estimate b (select I f (parameters I f n h sign a P A).circuit n i t mask ctrl) ()) := by
  have law := @root_same d F I f n h sign a G b D i t mask ctrl equal yes
  have H := exact_slot D ok time pairs
  rw [← estimateTicks_eq]
  intro E
  exact (H E).trans (law _)

end Physical
end
end OwfCommit.EstimatorCircuit
