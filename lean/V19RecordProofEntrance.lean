import V19RecordProofSetup
import V19RecordProofStart
import V19ResponderProofMass

/-! Entry to both retained banks, at the first clock of the physical sender. -/
namespace OwfCommit.V19RecordProofEntrance

open Matrix ClassicalInteraction ProverInstruments NativeSenderOpening V19FlowProofPlan
open V19ResponderProofMass (Starts)
open V19RecordProofSetup V19PublicKey
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {h : (V19Grid.schedule I.wire f).normal n = true} {sign : Bool} {a : ℕ}
  (G : V19RootScheduledSetup.Parameters I f n h sign a) (b : ℕ)
  {p k t : ℕ} (pad : Operator (2^p) →ₗ[ℂ] Operator G.circuit.memory)

theorem starts (P : Plan Unit (2^p) k)
    (ok : Starts (fun A B => A = pad B) G.circuit.initial P t) :
    Starts (rel G b pad 0) (installed G b).circuit.initial P t :=
  V19RecordProofStart.starts (G.trial none) (installed G b).W G.rootRef G.rootReference
    (outer G b) (V19HeavyBankSize.capacity I f n (installed G b).T) G.sourceRef G.sourceReference
    (used G b 0) G.circuit.initial pad P ok

end
end OwfCommit.V19RecordProofEntrance
