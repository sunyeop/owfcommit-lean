import OwfCommit.Recording.Roots.RootScheduledSetup
import OwfCommit.Recording.HeavySources.OpeningMap

/-! The original sender's opening comparison suffices for the scheduled
recorder. Tracing out the private root bank preserves the labels of both
openings, the verifier effect and the prepared state. -/
namespace OwfCommit.RootScheduledOpening
open ClassicalInteraction NativeSenderOpening ProverInstruments PublicHashKey RootScheduledSetup HeavyWorkspaceSender
noncomputable section

open private OwfCommit.FreshRootSetup.slots from OwfCommit.Recording.Roots.FreshRootSetup
open private OwfCommit.PublicModel.Protocol from OwfCommit.Binding.Reduction.PublicModel
variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d} {n : ℕ}
  {h : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {k : ℕ} {B : SenderSemantics}
  (G : Parameters I f n h sign k)

abbrev Original (a : B.Attack) :=
  OpeningRepresentation.Map
    (NativeSenderOpening.test G.circuit (OwfCommit.PublicModel.Protocol I f) n ((ExchangeGrammar.rule I.wire f).valid n))
    (B.openingTest (OwfCommit.PublicModel.Protocol I f) a n)

/-- The interpreted sender opening uses the original circuit and the
same public liveness predicate, so its representation is the identity. -/
def ofInterpreter (interp : Interpreter) (efficient : BitProtocol → Prop)
    (live : BitProtocol → ℕ → Transcript → Bool) (a : interp.Program)
    (circuit_eq : G.circuit = interp.circuit (OwfCommit.PublicModel.Protocol I f) a n)
    (live_eq : live (OwfCommit.PublicModel.Protocol I f) n = (ExchangeGrammar.rule I.wire f).valid n) :
    Original (B := interp.semantics efficient live) G a := by
  change OpeningRepresentation.Map
    (test G.circuit (OwfCommit.PublicModel.Protocol I f) n ((ExchangeGrammar.rule I.wire f).valid n))
    (test (interp.circuit (OwfCommit.PublicModel.Protocol I f) a n) (OwfCommit.PublicModel.Protocol I f) n
      (live (OwfCommit.PublicModel.Protocol I f) n))
  rw [circuit_eq,live_eq]
  exact OpeningRepresentation.Map.identity _

def installed (b : ℕ) {a : B.Attack} (original : Original G a) : ((G.setup b).input b).OpeningMap a :=
  let J := G.trial none
  let slots := OwfCommit.FreshRootSetup.slots I f n k
  HeavyOpeningMap.compose
    (HeavyOpeningMap.native G.circuit (retainedLayout J slots G.rootRef)
      (Layout.product G.circuit.output (retainedCount J slots G.rootRef))
      (retainedBlank J slots G.rootRef G.rootReference) (OwfCommit.PublicModel.Protocol I f) n
      ((ExchangeGrammar.rule I.wire f).valid n)) original

end
end OwfCommit.RootScheduledOpening
