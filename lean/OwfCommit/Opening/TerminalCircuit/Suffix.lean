import OwfCommit.Opening.TerminalCircuit.Machine
import OwfCommit.Arguments.Initialization.Edges
import OwfCommit.Arguments.Provers.ApproximatePrefix

/-! The remaining commitments form a measured script of bounded calls.
The conditional opening score reads exactly its original live output,
with zero contribution for an abort and without conditioning on success. -/
namespace OwfCommit.TerminalCircuitSuffix

open ArgumentReduction ClassicalInteraction GraphInteraction HamiltonianProtocol Matrix
open NativeSenderOpening ProverInstruments ProverResponseLaw NPStreamSource
open NPStreamGraphScore SharedOpeningProgram TerminalCircuitSupport
open ProverInitializationScript (Script)
open SenderMachine (memory width)
open TerminalCircuitMachine (local_score)
open scoped Classical
noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option maxRecDepth 2200

open private OwfCommit.NPApproximatePrefix.mean_map from OwfCommit.Arguments.Provers.ApproximatePrefix
open private OwfCommit.NPStreamDensity.program_finite from OwfCommit.Arguments.Provers.StreamDensity

set_option allowUnsafeReducibility true in
attribute [local reducible] NPGenerator.install SharedOpeningProgram.uniformFamily
  ProverInstruments.Family.machines

section Generic

variable {R : Relation} (A : Program R) (P : BitProtocol) (n : ℕ)
  (g : Frame Message) (t : Transcript)

local notation "bits" => width A.toHardware n
local notation "d0" => memory A.toHardware n
local notation "U" => uniformFamily R

def calls (P : BitProtocol) (n : ℕ) (g : Frame Message) := g.remaining.length * (1 + P.rounds n)

def historyWidth := A.gates.fuel n + P.receiverCoins n

abbrev Output (g : Frame Message) := Option (Commitments g.graph.vertices × Message)

def script : Script d0 (historyWidth A P n) (Output g) :=
  ProverInitializationEdges.edges A P n g.statement g.graph (historyWidth A P n) g.repetition g.remaining
    (Function.update g.earlier g.edge t) g.control

theorem valid : (script A P n g t).Valid :=
  ProverInitializationEdges.valid A P n _ _ _ _ (Nat.le_add_right ..) (Nat.le_add_left ..) _ _ _

def payoff {m : ℕ} (s : Fin m) (b : Bool) (o : Output g) (σ : Operator d0) : ℝ :=
  o.elim 0 fun y => OpeningTerminalScore.score A P n bits g.statement g.graph g.repetition y.1 y.2 s b σ

theorem law (ρ : State d0) :
    (script A P n g t).run (calls P n g) ρ = (NPStreamWire.suffix U A P n g t).run ρ :=
  (ProverInitializationEdges.edges_run A P n _ _ _ _ (Nat.le_add_right ..)
    (Nat.le_add_left ..) _ _ _ ρ).trans (OpeningCoinTerminal.suffix_run U A P n g t ρ)

end Generic

section Machine

variable {K : ReductionModel} {R : Relation} {d : ℕ → ℕ} {F : NativeTargetHash.Family}
  (D : WitnessPreservingReduction K R) (key : ProtocolGrid.KeyWire F) (f : FunctionFamily d)
  (A : Program R) (n : ℕ)
local notation "U" => uniformFamily R
local notation "gen" => @uniformGenerators R
local notation "len" => @uniformGenerator_polynomial R
local notation "wire" => PublicTheorem.protocol key f
local notation "rule" => ExchangeGrammar.rule key f
local notation "count" => NPGenerator.slots U gen D len A n
local notation "ref" => OpeningMachineSender.circuit A n D key f
local notation "mem" => memory A.toHardware n

theorem local_mean (x : Position ref wire n) (s : Fin count) (g : Frame Message)
    (control : x.control = OpeningLiveSend.encode n mem g)
    (seen : Seen U D A wire n gen rule s.val g x.transcript x.state) (b : Bool) :
    OpeningMixture.score (localTest ref wire n x) wire n b =
      scoreMean ((script A wire n g x.transcript).run (calls wire n g) x.state)
        (fun y => payoff A wire n g s b y.1 y.2.density) := by
  rw [local_score D key f A n x s g control seen b,law,NPStreamWire.finish]
  refine (OwfCommit.NPApproximatePrefix.mean_map _ _ _
    (OwfCommit.NPStreamDensity.program_finite _ _)).trans ?_
  apply scoreMean_congr
  rintro ⟨_ | ⟨rows,c⟩,σ⟩ _
  · rfl
  · simp only [NPStreamRounds.read,Option.map_some,OpeningTerminalExecution.terminal,
      payoff,Option.elim_some]
    rw [dite_eq_left (show (ref).memory = 2^(sourcePhysical A.toHardware n).memoryBits from rfl)]

end Machine
end
end OwfCommit.TerminalCircuitSuffix
