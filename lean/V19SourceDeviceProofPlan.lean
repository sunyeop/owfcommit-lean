import V19SourceDeviceProofFresh
import V19SourceDeviceProofEnd
import V19SourceDeviceProofBlank
import V19ParentProofLiftSource
import V19ParentProofLiftStages
import V19ParentProofRoot

/-! A guarded source call uses one bank for parent exchanges, stopped
root estimation, and a fresh post-mask read. -/
namespace OwfCommit.V19SourceDeviceProof
open ClassicalInteraction V19PublicKey V19IndexedWireHash
open V19UniformSender (width memory interpreter)
open V19FairTapeMachine (WidthCode)
open V19RoutineProofTrace (record)
open V19StackProofCode (Word)
open V19RecordProofConcrete (parameters)
open V19FreshProofScheduled (count)
open V19EndLiftProofSource (source bank)
open V19SlotProofValid (start)
open V19MotionProof (Exact)
open V19HeavyFreshTrial (Opened)
open V19GaugeProof (Run duration)
open V19KeyInjection (Tape)
open V19ParentProof (room ticks)
open V19EndProofDilation (implementation)
open private OwfCommit.V19PublicModel.positive from V19PublicModel
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] V19Grid.schedule V19MotionProof.ipull V19HeavyFreshTrial.fresh
  V19CommonPhysicalRoot.masks V19RootRepairGate.callback V19RootTerminalEstimate.estimateAt
  V19PublicModelSchedule.trials V19FiniteGateCompiler.precision RecorderInstrument.Plan.liveStopped
  V19EndLiftProofSource.root V19EndLiftProofSource.trial V19ParentProofRoot.stop
  V19ParentProofLift.guarded appended

variable {X : Type} {r n a b j g L B k l : X → ℕ} {u c : X → Word} {t : X → Transcript}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (H : V19UniformSender.Program)
    {h : ∀ x, (V19Grid.schedule I.wire f).normal (n x) = true}
    {i : ∀ x, Fin ((V19Grid.schedule I.wire f).copies.count (n x))}
    {sign : X → Bool}

local notation "A₀" => V19Grid.schedule I.wire f
local notation "R₀" => V19Abort.rule I.wire f
local notation "P₀" => V19PublicTheorem.protocol I.wire f
local notation "G₀" => (fun x => parameters I f (n x) (h x) (sign x) (a x) P₀ H)
local notation "e₀" => (fun x => start (p := width H (n x)) rfl (j x) (g x))
local notation "V₀" => (fun x => OwfCommit.V19PublicModel.positive I f (h x))
local notation "D₀" => (fun x => width H (n x) + j x + 2 + (g x+2))
local notation "length₀" => (fun x => V19FreshProofTrial.length I f R₀ (n x) (i x) 8)
local notation "duration₀" => (fun x => V19ParentProofRoot.clock I f (n x) (a x) (l x)
    ((G₀ x).precision (b x)))
local notation "reach₀" => (fun x => V19ParentProof.limit H I f (n x) (h x) (i x) (t x) (c x))

variable (root : V19RecordProofRoot.Family
      (D := fun x => width H (n x) + j x + 2 + (g x+2))
      (fun x => parameters I f (n x) (h x) (sign x) (a x)
        (V19PublicTheorem.protocol I.wire f) H)
      (fun _ => id) L (fun x => start (p := width H (n x)) rfl (j x) (g x)) r u b k l)
    (countFit : ∀ x, Nat.clog 2 (count I f (n x) (a x)) ≤ k x)
    (fit : ∀ x, width H (n x) ≤ k x)
    (bound : ∀ x, H.gates.fuel (n x) ≤ k x)
    (draw : ∀ x, V19FreshProofDraw.Fits I f (n x) (i x) (h x) (k x))
    (large : ∀ x, limit hf C W H (n x) (i x).val (B x) ≤ k x)
    (parent : ∀ x, room H I f (n x) (h x) (i x) ≤ k x)
    (reach : ∀ x, V19ParentProof.limit H I f (n x) (h x) (i x) (t x) (c x) ≤ L x) (tiny : ∀ x, L x ≤ 2^(n x))
    (cheap : ∀ x, V19FreshProofBound.cap I f H (n x) (L x) ≤ B x)

local notation "S₀" => (fun x => V19ParentProofRoot.stop root countFit x (i x))
local notation "last₀" => (fun x z p v =>
    sourceLast hf C W H ⟨n x,i x,z,p,v,sign x⟩ (B x) (fit x) (large x) (h x) (V₀ x) 0)
local notation "Q₀" => (fun x => appended H (h x) (i x) (bound x) (draw x)
    (j x) (g x) (last₀ x))
local notation "clock₀" => (fun x => ticks I f (n x) (h x) (i x) + (duration₀ x + length₀ x))

def plan (x : X) :
    Run (Opened I f (n x)) (2^(D₀ x)) (k x) (clock₀ x) :=
  V19ParentProofLift.guarded H I f (n x) (h x) (i x) (t x) (c x) (k x) (parent x)
    (j x) (g x) (S₀ x) (Q₀ x)

include reach tiny cheap in
theorem plan_exact (x : X) :
    Exact (e₀ x)
      (plan (t := t) (c := c) (i := i) hf C W H root countFit fit bound draw large parent x).plan
      (clock₀ x) (source (G₀ x) (b x) (i x) (t x) (c x)) := by
  refine V19ParentProofLift.source_exact H I f (n x) (h x) (i x) (t x) (c x) (k x)
    (parent x) (j x) (g x) (S₀ x) (Q₀ x) (sign x) (a x) (b x) ?_ ?_
  · intro p m v short
    exact V19ParentProofRoot.discards root countFit x (i x) p m v (short.trans (reach x))
      (V19ParentProofRoot.active I f H (n x) (i x) p m v ((short.trans (reach x)).trans (tiny x)))
  · intro p m v short
    rw [blank_zero I f (n x) (h x) (sign x) (a x) P₀ H]
    apply appended_exact H (h x) (i x) (bound x) (draw x) (j x) (g x) (last₀ x)
      p m v (L x) (short.trans (reach x)) (implementation P₀ H (n x)) (sign x) (V₀ x)
    intro z a c len
    exact source_exact hf C W H ⟨n x,i x,z,a,c,sign x⟩ (B x)
      (fit x) (large x) (h x) (V₀ x) 0 (len.trans (cheap x))

end
end OwfCommit.V19SourceDeviceProof
