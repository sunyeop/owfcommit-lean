import V19RootScheduledSetup
import V19HeavyOpeningMap

/-! The original sender's opening comparison suffices for the scheduled
recorder. Tracing out the private root bank preserves the labels of both
openings, the verifier effect and the prepared state. -/
namespace OwfCommit.V19RootScheduledOpening
open ClassicalInteraction NativeSenderOpening ProverInstruments V19PublicKey V19RootScheduledSetup V19HeavyWorkspaceSender
noncomputable section

open private OwfCommit.V19FreshRootSetup.slots from V19FreshRootSetup
open private OwfCommit.V19PublicModel.Protocol from V19PublicModel
variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d} {n : ℕ}
  {h : (V19Grid.schedule I.wire f).normal n = true} {sign : Bool} {k : ℕ} {B : SenderSemantics}
  (G : Parameters I f n h sign k)

abbrev Original (a : B.Attack) :=
  OpeningRepresentation.Map
    (NativeSenderOpening.test G.circuit (OwfCommit.V19PublicModel.Protocol I f) n ((V19Abort.rule I.wire f).valid n))
    (B.openingTest (OwfCommit.V19PublicModel.Protocol I f) a n)

/-- The interpreted sender opening uses the original circuit and the
same public liveness predicate, so its representation is the identity. -/
def ofInterpreter (interp : Interpreter) (efficient : BitProtocol → Prop)
    (live : BitProtocol → ℕ → Transcript → Bool) (a : interp.Program)
    (circuit_eq : G.circuit = interp.circuit (OwfCommit.V19PublicModel.Protocol I f) a n)
    (live_eq : live (OwfCommit.V19PublicModel.Protocol I f) n = (V19Abort.rule I.wire f).valid n) :
    Original (B := interp.semantics efficient live) G a := by
  change OpeningRepresentation.Map
    (test G.circuit (OwfCommit.V19PublicModel.Protocol I f) n ((V19Abort.rule I.wire f).valid n))
    (test (interp.circuit (OwfCommit.V19PublicModel.Protocol I f) a n) (OwfCommit.V19PublicModel.Protocol I f) n
      (live (OwfCommit.V19PublicModel.Protocol I f) n))
  rw [circuit_eq,live_eq]
  exact OpeningRepresentation.Map.identity _

def installed (b : ℕ) {a : B.Attack} (original : Original G a) : ((G.setup b).input b).OpeningMap a :=
  let J := G.trial none
  let slots := OwfCommit.V19FreshRootSetup.slots I f n k
  V19HeavyOpeningMap.compose
    (V19HeavyOpeningMap.native G.circuit (retainedLayout J slots G.rootRef)
      (Layout.product G.circuit.output (retainedCount J slots G.rootRef))
      (retainedBlank J slots G.rootRef G.rootReference) (OwfCommit.V19PublicModel.Protocol I f) n
      ((V19Abort.rule I.wire f).valid n)) original

end
end OwfCommit.V19RootScheduledOpening
