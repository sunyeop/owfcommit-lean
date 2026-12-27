import OwfCommit.Recording.SourceCircuit.Model
import OwfCommit.Recording.SourceCircuit.Word
import OwfCommit.Extraction.TerminalLift.SourceNative

/-! The terminal labels of both recorder uses follow by deterministic
classical maps of the measured bit and system coordinate. -/
namespace OwfCommit.SourceCircuit
open SenderMemoryModel (Position protocol sender)
open RepairOperation (ipull ipull_readout)
open HeavyWitnessInstrument (fine)
open HeavyFreshTrial (Opened)
open SecondReadout Matrix PublicHashKey
open SenderMemoryActual (measured readWord)
open SenderMemoryEffects (obs)
open SenderMemoryDilation (implementation)
open SenderMachine (Program memory width)
open PhysicalReadout (system)
open FiniteGateSet (basis)
open private OwfCommit.HeavyWitnessInstrument.shortLabel from OwfCommit.Recording.HeavySources.WitnessInstrument
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 260000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] ProtocolGrid.schedule RepairOperation.ipull
  HeavyFreshTrial.encode UnlistedOpening.publicWord HeavyWitnessInstrument.fine

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    (H : Program) {n : ℕ} {i : Fin ((ProtocolGrid.schedule I.wire f).copies.count n)}
    (p : Position I f H n) (D : Second I f H n i p) (G : PhysicalReadout.Dilation
      (NativeSenderOpening.localTest (sender I f H n) (protocol I f) n p).dim)
    (h : (ProtocolGrid.schedule I.wire f).normal n = true)
    (positive : 1 ≤ n) (blank : Fin (memory H n))

local notation "C" => sender I f H n
local notation "R" => ExchangeGrammar.rule I.wire f
local notation "T₀" => (((fine D G).afterChannel ((C).prepare p.transcript p.control)).asInstrument blank)

theorem witness_label (x : Option (Bool × Fin (Row.space G))) :
    outcome H p D h positive (x.bind fun y => tag (p := width H n) y.1 (Row.system G y.2)) =
      HeavyFreshTrial.encode I f n i h (HeavyWitnessInstrument.decode (F := F) C n
        p.transcript p.control (OwfCommit.HeavyWitnessInstrument.shortLabel I f C R n i
          positive p D G x)) := by
  cases x with
  | none => rfl
  | some y =>
    simp only [outcome,tag,Option.bind_some,Fin.cons_zero,Fin.tail_cons,Equiv.apply_symm_apply,
      HeavyWitnessInstrument.decode,OwfCommit.HeavyWitnessInstrument.shortLabel]
    cases UnlistedOpening.publicWord D positive <;> rfl

theorem witness_pull (A : Opened I f n → Operator (memory H n)) :
    ipull (capture D G ((C).prepare p.transcript p.control) blank (tag (p := width H n))) (A ∘ outcome H p D h positive) =
      ipull (RecorderMarginals.readout
        (RecorderMarginals.readout T₀
          (OwfCommit.HeavyWitnessInstrument.shortLabel I f C R n i positive p D G))
        (HeavyFreshTrial.encode I f n i h ∘
          HeavyWitnessInstrument.decode (F := F) C n p.transcript p.control)) A := by
  unfold capture
  rw [ipull_readout,ipull_readout,ipull_readout]
  apply congrArg (ipull T₀)
  funext y
  exact congrArg A (witness_label H p D G h positive y)

theorem word_pull (test : Option (Bits (F.width n)) → Bool) (empty : test none = false) :
    ipull (capture D G ((C).prepare p.transcript p.control) blank (tag (p := width H n)))
      (obs test ∘ wordOf (UnlistedOpening.publicWord D positive)) =
    ipull (((ReadInstrument.terminal D G
      (UnlistedOpening.publicWord D positive)).afterChannel
      ((C).prepare p.transcript p.control)).asInstrument blank) (obs test) := by
  let label := fun y : Bool × Fin (Row.space G) =>
    (Fin.cons y.1 ((basis _).symm (Row.system G y.2)) : Bits (width H n+1))
  refine Eq.trans ?_ (project_word D G ((C).prepare p.transcript p.control)
    blank _ test empty label)
  unfold capture
  rw [ipull_readout,ipull_readout]
  apply congrArg (ipull T₀)
  funext y
  cases y <;> rfl

end
end OwfCommit.SourceCircuit
