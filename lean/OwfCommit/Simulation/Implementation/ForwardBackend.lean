import OwfCommit.Simulation.Implementation.ForwardLift
import OwfCommit.Simulation.Implementation.ForwardZero

/-! The existing canonical tape columns transferred to the binary layout by
the same coherent extension at every source instruction. -/
namespace OwfCommit.SZKForwardBackend

open ClassicalInteraction GuessCircuitCost Matrix SimulatorCost VerifiedSimulation
open SZKForwardLift SZKForwardZero SZKPhaseLayout SZKSimulatorBackend
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 300000

open private OwfCommit.GuessCircuitCost.Backend.mapSum_add OwfCommit.GuessCircuitCost.size_pos from OwfCommit.Binding.GuessCircuitCost

section Padding

variable {G : GateSet} {d : ℕ} (I : Instrument Bool d)

def paddedCode (code : List (Step G (d * InstrumentDilation.workspace I))) :
    List (Step (gateSet G) (d * 2 ^ width I)) :=
  liftWord (recordInjection I) code

@[simp] theorem paddedCode_length (code : List (Step G (d * InstrumentDilation.workspace I))) :
    (paddedCode I code).length = code.length := liftWord_length _ _

theorem paddedCode_apply (code : List (Step G (d * InstrumentDilation.workspace I)))
    (C : RewindCircuit.Rect d (d * InstrumentDilation.workspace I)) :
    run (paddedCode I code) * (padding I * C) = padding I * (run code * C) := by
  change run (liftWord (recordInjection I) code) * (injection (recordInjection I) * C) =
    injection (recordInjection I) * (run code * C)
  rw [← Matrix.mul_assoc, run_liftWord_injection, Matrix.mul_assoc]

/-- The initialized padded word uses the old initialized certificate and the
actual instructions, in their original chronological order. -/
theorem padded_initialized {O : Type} (code : O → List (Step G (d * InstrumentDilation.workspace I)))
    (ops : List O)
    (canonical : interpret (run ∘ code) ops *
      InstrumentDilation.zeroEmbedding d (InstrumentDilation.blank I) = InstrumentDilation.embed I) :
    SZKPhaseBackend.ForwardInitialized I (paddedCode I ∘ code) ops := by
  change interpret (fun op => run (paddedCode I (code op))) ops *
    (show RewindCircuit.Rect d (d * 2 ^ width I) from (padded I).zeroInput) = embed I
  rw [show (interpret (fun op => run (paddedCode I (code op))) ops) =
      extend (recordInjection I) (interpret (run ∘ code) ops) from interpret_liftWord _ _ _,
    ← padding_zeroInput I]
  have action := extend_injection (recordInjection I) (interpret (run ∘ code) ops)
  change extend (recordInjection I) (interpret (run ∘ code) ops) * padding I =
    padding I * interpret (run ∘ code) ops at action
  rw [← Matrix.mul_assoc, action, Matrix.mul_assoc, canonical, padding_embed]

end Padding

section Native

variable {A : NativePrograms} {G : GateSet} {P : BitProtocol}

attribute [local irreducible] SZKSimulatorDilation.tapeInstrument

abbrev CanonicalCode (A : NativePrograms) (G : GateSet) (P : BitProtocol) :=
  ∀ (V : A.Verifier) (J : Round), ForwardOp P J.n J.h →
    List (Step G (J.d * InstrumentDilation.workspace (SZKSimulatorDilation.tapeInstrument (P := P) V J)))

/-- The canonical forward input and its cost certificates. It has no phase
fields and needs no padded forward certificate. -/
structure Canonical (A : NativePrograms) (G : GateSet) (P : BitProtocol) where
  protocol : ProtocolPolynomial P
  allocation : ∀ (_ : A.Verifier) (J : Round), ForwardOp P J.n J.h → ℕ
  allocation_bound : ∀ V, ∃ c k : ℕ, ∀ J op, allocation V J op ≤ c * J.size ^ k
  workspace_bound : ∀ V J,
    Nat.clog 2 (InstrumentDilation.workspace (SZKSimulatorDilation.tapeInstrument (P := P) V J)) ≤
      resourceSize P J (allocation V J)
  code : CanonicalCode A G P
  stages : ∀ V J, ForwardStages V J (code V J)
  generate : ∀ (_ : A.Verifier) (J : Round), ForwardOp P J.n J.h → ℕ
  forward_bound : ∀ V, ∃ c k : ℕ, ∀ J op,
    (code V J op).length + generate V J op ≤ c * resourceSize P J (allocation V J) ^ k
  other : A.Verifier → Round → ℕ
  other_bound : ∀ V, ∃ c k : ℕ, ∀ J, other V J ≤ c * resourceSize P J (allocation V J) ^ k

namespace Canonical

variable (S : Canonical A G P)

/-- Allow one extra workspace bit. Charging one unit to every scheduled
forward slot keeps the public per-slot allocation rule uniform. -/
def paddedAllocation (V : A.Verifier) (J : Round) (op : ForwardOp P J.n J.h) : ℕ :=
  S.allocation V J op + 1

theorem paddedResource (V : A.Verifier) (J : Round) :
    resourceSize P J (S.paddedAllocation V J) =
      resourceSize P J (S.allocation V J) + (forward P J.n J.h).length := by
  have ones : ∀ l : List (ForwardOp P J.n J.h), (l.map (fun _ => (1 : ℕ))).sum = l.length := by
    intro l
    simp
  unfold resourceSize paddedAllocation
  rw [OwfCommit.GuessCircuitCost.Backend.mapSum_add, ones, Nat.add_assoc]

private theorem resource_le (V : A.Verifier) (J : Round) :
    resourceSize P J (S.allocation V J) ≤ resourceSize P J (S.paddedAllocation V J) := by
  rw [S.paddedResource]
  exact Nat.le_add_right _ _

theorem padded_width (V : A.Verifier) (J : Round) :
    width (SZKSimulatorDilation.tapeInstrument (P := P) V J) ≤
      resourceSize P J (S.paddedAllocation V J) := by
  have h := S.workspace_bound V J
  have slots := forward_length P J.n J.h
  rw [S.paddedResource]
  change Nat.clog 2 (InstrumentDilation.workspace (SZKSimulatorDilation.tapeInstrument (P := P) V J)) + 1 ≤ _
  omega

def stage (V : A.Verifier) (J : Round) (i : ℕ) :
    RewindCircuit.Rect J.d (J.d * 2 ^ width (SZKSimulatorDilation.tapeInstrument (P := P) V J)) :=
  padding (SZKSimulatorDilation.tapeInstrument (P := P) V J) * (S.stages V J).stage i

theorem stage_start (V : A.Verifier) (J : Round) :
    S.stage V J 0 = (padded (SZKSimulatorDilation.tapeInstrument (P := P) V J)).zeroInput := by
  rw [stage, (S.stages V J).start]
  exact padding_zeroInput _

theorem stage_advance (V : A.Verifier) (J : Round) (i : Fin (forward P J.n J.h).length) :
    run (G := gateSet G)
      (w := J.d * 2 ^ width (SZKSimulatorDilation.tapeInstrument (P := P) V J))
      (paddedCode (SZKSimulatorDilation.tapeInstrument (P := P) V J)
      (S.code V J ((forward P J.n J.h).get i))) *
      S.stage V J i.val = S.stage V J (i.val+1) := by
  rw [stage, paddedCode_apply, (S.stages V J).advance, stage]

theorem stage_finished (V : A.Verifier) (J : Round) :
    S.stage V J (forward P J.n J.h).length =
      embed (SZKSimulatorDilation.tapeInstrument (P := P) V J) := by
  rw [stage, ForwardStages.finished, padding_embed]

/-- Construct the padded forward compiler in the enlarged direct-sum
alphabet. Every canonical instruction contributes one abstract instruction. -/
def toForward : SZKPhaseBackend.Forward A (gateSet G) P where
  protocol := S.protocol
  allocation := S.paddedAllocation
  allocation_bound V := by
    obtain ⟨c,k,bound⟩ := S.allocation_bound V
    refine ⟨c+1,k,fun J op => ?_⟩
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add (bound J op) (Nat.one_le_pow _ _ (OwfCommit.GuessCircuitCost.size_pos ..))
  width_bound := S.padded_width
  code V J op := paddedCode (SZKSimulatorDilation.tapeInstrument (P := P) V J) (S.code V J op)
  initialized V J := padded_initialized _ _ _ (ForwardStages.initialized V J (S.stages V J))
  generate := S.generate
  forward_bound V := by
    obtain ⟨c,k,bound⟩ := S.forward_bound V
    refine ⟨c,k,fun J op => ?_⟩
    change (paddedCode (SZKSimulatorDilation.tapeInstrument (P := P) V J) (S.code V J op)).length +
      S.generate V J op ≤ _
    rw [paddedCode_length]
    exact (bound J op).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (S.resource_le V J) _))
  other := S.other
  other_bound V := by
    obtain ⟨c,k,bound⟩ := S.other_bound V
    exact ⟨c,k,fun J => (bound J).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (S.resource_le V J) _))⟩

@[simp] theorem toForward_code_length (V : A.Verifier) (J : Round) (op : ForwardOp P J.n J.h) :
    (S.toForward.code V J op).length = (S.code V J op).length := paddedCode_length _ _

def backend : GuessCircuitCost.Backend A (SZKPhaseGates.gateSet (gateSet G)) P := S.toForward.backend

/-- The forward portion of an existing canonical certificate can also be reused. -/
def ofPrimitiveSynthesis (old : PrimitiveSynthesis A G P) : Canonical A G P where
  protocol := old.protocol
  allocation := old.allocation
  allocation_bound := old.allocation_bound
  workspace_bound := old.workspace_bound
  code := old.forwardCode
  stages := old.stages
  generate V J op := old.generate V J (.inl op)
  forward_bound V := by
    obtain ⟨c,k,bound⟩ := old.primitive_bound V
    exact ⟨c,k,fun J op => bound J (.inl op)⟩
  other := old.other
  other_bound := old.other_bound

end Canonical
end Native
end
end OwfCommit.SZKForwardBackend
