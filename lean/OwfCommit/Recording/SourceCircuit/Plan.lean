import OwfCommit.Recording.SourceCircuit.Fresh
import OwfCommit.Recording.SourceCircuit.End
import OwfCommit.Recording.SourceCircuit.Blank
import OwfCommit.Recording.ParentCircuit.LiftSource
import OwfCommit.Recording.ParentCircuit.LiftStages
import OwfCommit.Recording.ParentCircuit.Root

/-! A guarded source call uses one bank for parent exchanges, stopped
root estimation, and a fresh post-mask read. -/
namespace OwfCommit.SourceCircuit
open ClassicalInteraction PublicHashKey IndexedWireHash
open SenderMachine (width memory interpreter)
open FairTapeMachine (WidthCode)
open WordAlgorithmTrace (record)
open StackProgramCode (Word)
open RecorderControllerConcrete (parameters)
open RootCircuitScheduled (count)
open TerminalLiftSource (source bank)
open TrialWireValid (start)
open RepairOperation (Exact)
open HeavyFreshTrial (Opened)
open TrialSubspace (Run duration)
open KeyInjection (Tape)
open ParentCircuit (room ticks)
open SenderMemoryDilation (implementation)
open private OwfCommit.PublicModel.positive from OwfCommit.Binding.Reduction.PublicModel
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ProtocolGrid.schedule RepairOperation.ipull HeavyFreshTrial.fresh
  CommonPhysicalRoot.masks RootRepairGate.callback RootTerminalEstimate.estimateAt
  PublicModelSchedule.trials FiniteGateCompiler.precision RecorderInstrument.Plan.liveStopped
  TerminalLiftSource.root TerminalLiftSource.trial ParentCircuitRoot.stop
  ParentCircuitLift.guarded appended

variable {X : Type} {r n a b j g L B k l : X → ℕ} {u c : X → Word} {t : X → Transcript}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (H : SenderMachine.Program)
    {h : ∀ x, (ProtocolGrid.schedule I.wire f).normal (n x) = true}
    {i : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).copies.count (n x))}
    {sign : X → Bool}

local notation "A₀" => ProtocolGrid.schedule I.wire f
local notation "R₀" => ExchangeGrammar.rule I.wire f
local notation "P₀" => PublicTheorem.protocol I.wire f
local notation "G₀" => (fun x => parameters I f (n x) (h x) (sign x) (a x) P₀ H)
local notation "e₀" => (fun x => start (p := width H (n x)) rfl (j x) (g x))
local notation "V₀" => (fun x => OwfCommit.PublicModel.positive I f (h x))
local notation "D₀" => (fun x => width H (n x) + j x + 2 + (g x+2))
local notation "length₀" => (fun x => RootCircuitTrial.length I f R₀ (n x) (i x) 8)
local notation "duration₀" => (fun x => ParentCircuitRoot.clock I f (n x) (a x) (l x)
    ((G₀ x).precision (b x)))
local notation "reach₀" => (fun x => ParentCircuit.limit H I f (n x) (h x) (i x) (t x) (c x))

variable (root : RecorderControllerRoot.Family
      (D := fun x => width H (n x) + j x + 2 + (g x+2))
      (fun x => parameters I f (n x) (h x) (sign x) (a x)
        (PublicTheorem.protocol I.wire f) H)
      (fun _ => id) L (fun x => start (p := width H (n x)) rfl (j x) (g x)) r u b k l)
    (countFit : ∀ x, Nat.clog 2 (count I f (n x) (a x)) ≤ k x)
    (fit : ∀ x, width H (n x) ≤ k x)
    (bound : ∀ x, H.gates.fuel (n x) ≤ k x)
    (draw : ∀ x, RootCircuitDraw.Fits I f (n x) (i x) (h x) (k x))
    (large : ∀ x, limit hf C W H (n x) (i x).val (B x) ≤ k x)
    (parent : ∀ x, room H I f (n x) (h x) (i x) ≤ k x)
    (reach : ∀ x, ParentCircuit.limit H I f (n x) (h x) (i x) (t x) (c x) ≤ L x) (tiny : ∀ x, L x ≤ 2^(n x))
    (cheap : ∀ x, RootCircuitBound.cap I f H (n x) (L x) ≤ B x)

local notation "S₀" => (fun x => ParentCircuitRoot.stop root countFit x (i x))
local notation "last₀" => (fun x z p v =>
    sourceLast hf C W H ⟨n x,i x,z,p,v,sign x⟩ (B x) (fit x) (large x) (h x) (V₀ x) 0)
local notation "Q₀" => (fun x => appended H (h x) (i x) (bound x) (draw x)
    (j x) (g x) (last₀ x))
local notation "clock₀" => (fun x => ticks I f (n x) (h x) (i x) + (duration₀ x + length₀ x))

def plan (x : X) :
    Run (Opened I f (n x)) (2^(D₀ x)) (k x) (clock₀ x) :=
  ParentCircuitLift.guarded H I f (n x) (h x) (i x) (t x) (c x) (k x) (parent x)
    (j x) (g x) (S₀ x) (Q₀ x)

include reach tiny cheap in
theorem plan_exact (x : X) :
    Exact (e₀ x)
      (plan (t := t) (c := c) (i := i) hf C W H root countFit fit bound draw large parent x).plan
      (clock₀ x) (source (G₀ x) (b x) (i x) (t x) (c x)) := by
  refine ParentCircuitLift.source_exact H I f (n x) (h x) (i x) (t x) (c x) (k x)
    (parent x) (j x) (g x) (S₀ x) (Q₀ x) (sign x) (a x) (b x) ?_ ?_
  · intro p m v short
    exact ParentCircuitRoot.discards root countFit x (i x) p m v (short.trans (reach x))
      (ParentCircuitRoot.active I f H (n x) (i x) p m v ((short.trans (reach x)).trans (tiny x)))
  · intro p m v short
    rw [blank_zero I f (n x) (h x) (sign x) (a x) P₀ H]
    apply appended_exact H (h x) (i x) (bound x) (draw x) (j x) (g x) (last₀ x)
      p m v (L x) (short.trans (reach x)) (implementation P₀ H (n x)) (sign x) (V₀ x)
    intro z a c len
    exact source_exact hf C W H ⟨n x,i x,z,a,c,sign x⟩ (B x)
      (fit x) (large x) (h x) (V₀ x) 0 (len.trans (cheap x))

end
end OwfCommit.SourceCircuit
