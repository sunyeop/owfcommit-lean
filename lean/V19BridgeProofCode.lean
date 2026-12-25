import V19BridgeProofBlock
import V19BridgeProofOutside

/-! Typed blocks and observable replies for the first and terminal calls. The same encodings are accepted by the concrete source and adaptive machines. -/
namespace OwfCommit.V19BridgeProofCode

open ClassicalInteraction NativeSenderOpening
open V19StackProofCode (Word)
open V19NPRowCodec (encodeNat encodeTranscript)
open V19SharedOpeningProgram (Hardware adaptive adaptivePhysical guarded sourcePhysical SourceWord)
open V19SharedOpening (report observe decodeReport)
open V19UniformSender (memory width initialized initializeSource)
open V19BridgeProofFields V19BridgeProofQuery
open V19OpeningLiveSend (graphQuery encode)
open V19RoutineProofTotal (output)
open V19BridgeProofObserve (request native op answer)
open V19BridgeProofDispatch (Outside)
open V19BridgeProofInstall (Installed Call Readback)
open V19GateOpening (Read Send inputBlank)
open V19FiniteGateSet (gates)
open V19UniformSender (Query)
open V19SharedOpeningProgram (guarded_false)
open ProverInstruments (State Action)
noncomputable section
open SimulatorCost (Step)
open V19GateStream (unary)
open V19BridgeProofOutside (testOf)
set_option quotPrecheck false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2200

structure Block (p : ℕ) where
  env : ℕ
  steps : List (Step gates (2^(p+env)))

namespace Block
variable {p : ℕ} (B : Block p)

def word := V19BridgeProofBlock.word p B.env B.steps

def description := V19BridgeProofBlock.description p B.env B.steps

def encode := V19GateStream.encode B.description

def prepare := (initialized B.word).prepare.actual

def read (reply : Fin (2^B.env) → Bool) :=
  (⟨initialized B.word,reply⟩ : Read gates gates (2^p)).actual

def initial := V19InverterGateError.evolve
  (initializeSource ⟨p,B.word⟩).prepare.actual inputBlank

def send (reply : Fin (2^B.env) → Word) :=
  B.word.record fun i => decodeReport (reply i)

end Block

def payload (n : ℕ) (t : Transcript) (c : Word) : Word :=
  unary n ++ encodeTranscript t ++ GraphWire.frame c

structure Boot (p : ℕ) where
  seed : Block p
  first : Block p
  reply : Fin (2^first.env) → Word

def Boot.run {p : ℕ} (b : Boot p) := (b.first.send b.reply).run b.seed.initial

structure Last (p : ℕ) where
  prepare : Block p
  read : Block p
  reply : Fin (2^read.env) → Bool
  label : Fin (2^p) → Word

def Last.test {p : ℕ} (B : Last p) (t : Transcript) (ρ : State (2^p)) :=
  testOf t ρ B.prepare.prepare (B.read.read B.reply) B.label

end
end OwfCommit.V19BridgeProofCode
