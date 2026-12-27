import OwfCommit.Extraction.TerminalLift.Path
import OwfCommit.Recording.Controller.Retain

/-! Evaluating the retained terminal against a classical test first extends
the native observable by identities. It therefore restricts on any number
of used outer slots, including after an arbitrary preceding history. -/
namespace OwfCommit.TerminalLift
open ClassicalInteraction Matrix NativeSenderOpening ProverInstruments HeavyWorkspaceSender
open UniformCollisionReadout PhysicalReadout PublicHashKey SenderMemoryEffects
open HeavyParentInstrument EffectBound ResponseSamplerEmbed
open HeavyWorkspaceReflection InstrumentReflection ReadInstrument
open ContinuationTrial (phaseProduct)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) {w : ℕ} (memory : Layout C.memory w) (opening : Layout C.output w)
  (blank : Fin w) (R : PublicStop.Rule) (n : ℕ)
  (i : Fin ((ProtocolGrid.schedule I.wire f).copies.count n)) (L : Implementation C)
  (negate : Bool) (positive : 1 ≤ n)

local notation "A" => ProtocolGrid.schedule I.wire f
local notation "P" => R.protocol (A).copies.protocol
local notation "C₊" => circuit C memory opening blank
local notation "L₊" => implementation C memory opening blank L
local notation "up" => enlarge I f C memory opening blank R n
local notation "row₊" => enlargeRow I f C memory opening blank R n i

open KeyInjection (Tape)
open MeasuredProgramPlan ResponseSamplerLink RecorderControllerRetain
open HeavyHistoryWorkspace (onData)
open RetainedWorkspace (dim)
open RepairOperation (restrict_data)

private theorem extend_zero {m w : ℕ} (B : Layout m w) : B.extend B (0 : Operator m) = 0 := by
  ext a b : 1
  simp [Layout.extend]

theorem terminal_extend (small : Fin C.memory) (large : Fin memory.dim)
    (tape : Tape A n) (a : Bits (F.width n)) (entry : Option (Bits (F.width n)))
    (t : Transcript) (c : C.Control) (test : Option (Bits (F.width n)) → Bool)
    (failure : test none = false) :
    pull (terminalCode I f C₊ R n i L₊ negate positive large tape a entry t c) (obs test) =
    memory.extend memory (pull (terminalCode I f C R n i L negate positive small tape a entry t c) (obs test)) := by
  let p : Position C P n := ⟨tape,t,c,C.initial⟩
  have hp : SenderCollision.parse A R C₊ n i ⟨tape,t,c,(C₊).initial⟩ =
      (SenderCollision.parse A R C n i ⟨tape,t,c,C.initial⟩).map (row₊ p) :=
    parse I f C memory opening blank R n i p
  unfold terminalCode
  dsimp only
  rw [hp]
  cases SenderCollision.parse A R C n i ⟨tape,t,c,C.initial⟩ with
  | none => simp only [Option.map_none,pull_constant,obs,failure,Bool.false_eq_true,ite_false,extend_zero]
  | some D =>
    dsimp only [Option.map_some]
    have same : (row₊ p D).head = D.head := rfl
    rw [same]
    split
    · exact row_extend I f C memory opening blank R n i L negate positive p D a small large test failure
    · simp only [pull_constant,obs,failure,Bool.false_eq_true,ite_false,extend_zero]

variable {X : Type} [Fintype X] (J : Instrument X C.memory) (slots r : ℕ) (ref : Fin r)

abbrev retained (C : Circuit) (L : Implementation C) {X : Type} [Fintype X]
    (J : Instrument X C.memory) (slots r : ℕ) (ref : Fin r) :
    Implementation (retainedCircuit C J slots r ref) :=
  implementation C (retainedLayout J slots r) (Layout.product C.output (retainedCount J slots r))
    (retainedBlank J slots r ref) L

theorem retained_extend (small : Fin C.memory) (large : Fin (dim J slots r))
    (tape : Tape A n) (a : Bits (F.width n)) (entry : Option (Bits (F.width n)))
    (t : Transcript) (c : C.Control) (test : Option (Bits (F.width n)) → Bool)
    (failure : test none = false) :
    pull (terminalCode I f (retainedCircuit C J slots r ref) R n i (retained C L J slots r ref)
      negate positive large tape a entry t c) (obs test) =
    onData J slots r (pull (terminalCode I f C R n i L negate positive small tape a entry t c) (obs test)) :=
  terminal_extend I f C (retainedLayout J slots r) (Layout.product C.output (retainedCount J slots r))
    (retainedBlank J slots r ref) R n i L negate positive small large tape a entry t c test failure

local notation "base" => retainedCircuit C J slots r ref
local notation "lift" => retained C L J slots r ref

theorem terminal {Y : Type} [Fintype Y] (J' : Instrument Y (dim J slots r))
    (s r' : ℕ) (ref' : Fin r') (used : ℕ)
    {D k finish : ℕ} (pad : Operator D → Operator C.memory)
    (small : Fin C.memory) (middle : Fin (dim J slots r)) (large : Fin (dim J' s r'))
    (tape : Tape A n) (a : Bits (F.width n)) (entry : Option (Bits (F.width n)))
    (t : Transcript) (c : C.Control) (Q : Plan (Option (Bits (F.width n))) D k)
    (ok : Final (fun x y => x = pad y) Q finish
      (terminalCode I f C R n i L negate positive small tape a entry t c)) :
    Final (relation J' s r' used (onData J slots r ∘ pad)) Q finish
      (terminalCode I f (retainedCircuit base J' s r' ref') R n i (retained base lift J' s r' ref')
        negate positive large tape a entry t c) := by
  intro test failure
  have eq : pull (terminalCode I f C R n i L negate positive small tape a entry t c) (obs test) =
      pad (eval Q finish [] (obs test)) := ok test failure
  change relation J' s r' used (onData J slots r ∘ pad)
    (pull _ (obs test)) (eval Q finish [] (obs test))
  unfold relation
  rw [retained_extend I f base R n i lift negate positive J' s r' ref' middle large tape a entry t c test failure,
    retained_extend I f C R n i L negate positive J slots r ref small middle tape a entry t c test failure,
    eq]
  exact restrict_data _

end
end OwfCommit.TerminalLift
