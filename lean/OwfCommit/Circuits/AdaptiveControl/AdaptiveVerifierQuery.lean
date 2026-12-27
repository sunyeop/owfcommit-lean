import OwfCommit.Arguments.Verifiers.RoundInput

/-!
# Classical queries to the adaptive verifier

Each request identifies the public round, the previous edge commitments, the first
failed exchange if any, and the current phase. The observer receives a measurement
outcome after these fields.
-/
namespace OwfCommit.AdaptiveVerifierQuery

open ClassicalInteraction GuessCircuitCost HamiltonianProtocol NPRowCodec

/-- The verifier replies to an incoming commitment message, chooses the challenge, receives
the response or processes an abort. -/
inductive Phase where
  | reply (edgeIndex : ℕ) (current : Transcript) (incoming : Message)
  | challenge
  | deliver (response : Message)
  | abort

/-- The history belongs to the graph size specified by the round. A stopped exchange records
the edge index and the message that arrived. -/
structure Query where
  round : Round
  history : Commitments round.h
  stopped : Option (ℕ × Message)
  phase : Phase

namespace Query

private def encodePhase : Phase → Message
  | .reply edgeIndex current incoming =>
      false::false::(encodeNat edgeIndex ++ encodeTranscript current ++ GraphWire.frame incoming)
  | .challenge => [false,true]
  | .deliver response => true::false::GraphWire.frame response
  | .abort => [true,true]

private def parsePhase : Message → Option (Phase × Message)
  | false::false::input => do
    let (edgeIndex,rest) ← parseNat input
    let (current,rest) ← parseTranscript rest
    let (incoming,tail) ← GraphWire.parseFrame rest
    pure (.reply edgeIndex current incoming,tail)
  | false::true::tail => some (.challenge,tail)
  | true::false::input => (GraphWire.parseFrame input).map fun (response,tail) => (.deliver response,tail)
  | true::true::tail => some (.abort,tail)
  | _ => none

@[simp] private theorem parsePhase_append (phase : Phase) (tail : Message) :
    parsePhase (encodePhase phase ++ tail) = some (phase,tail) := by
  cases phase <;> simp [encodePhase,parsePhase,parseNat_append,parseTranscript_append,List.append_assoc]

open private OwfCommit.GraphWire.edgeVector OwfCommit.GraphWire.restoreEdges
  OwfCommit.GraphWire.restoreEdges_edgeVector from OwfCommit.Arguments.Graph.GraphWire

private def encodeHistory {h : ℕ} (history : Commitments h) : Message :=
  GraphWire.encodeVector encodeTranscript (OwfCommit.GraphWire.edgeVector history)

private def parseHistory (h : ℕ) (input : Message) : Option (Commitments h × Message) := do
  let (history,tail) ← GraphWire.parseVector parseTranscript (edgeOrder h).length input
  pure (OwfCommit.GraphWire.restoreEdges history,tail)

@[simp] private theorem parseHistory_append {h : ℕ} (history : Commitments h) (tail : Message) :
    parseHistory h (encodeHistory history ++ tail) = some (history,tail) := by
  simp [parseHistory,encodeHistory,GraphWire.parseVector_append encodeTranscript parseTranscript
    parseTranscript_append,OwfCommit.GraphWire.restoreEdges_edgeVector]

private def encodeStopped : Option (ℕ × Message) → Message
  | none => [false]
  | some (edgeIndex,incoming) => true::(encodeNat edgeIndex ++ GraphWire.frame incoming)

private def parseStopped : Message → Option (Option (ℕ × Message) × Message)
  | [] => none
  | false::tail => some (none,tail)
  | true::input => do
    let (edgeIndex,rest) ← parseNat input
    let (incoming,tail) ← GraphWire.parseFrame rest
    pure (some (edgeIndex,incoming),tail)

@[simp] private theorem parseStopped_append (stopped : Option (ℕ × Message)) (tail : Message) :
    parseStopped (encodeStopped stopped ++ tail) = some (stopped,tail) := by
  rcases stopped with _ | ⟨edgeIndex,incoming⟩ <;>
    simp [encodeStopped,parseStopped,parseNat_append,List.append_assoc]

/-- Keep the received packet and response as raw framed words. Their
contents can be malformed and still belong to a verifier query. -/
def encode (q : Query) : Message :=
  encodePhase q.phase ++ (GraphWire.frame (RoundInput.input q.round) ++
    (encodeHistory q.history ++ encodeStopped q.stopped))

/-- Decode a query and return the unconsumed suffix for the observer. -/
def parse (input : Message) : Option (Query × Message) := do
  let (phase,rest) ← parsePhase input
  let (roundBytes,rest) ← GraphWire.parseFrame rest
  let round ← RoundInput.parse roundBytes
  let (history,rest) ← parseHistory round.h rest
  let (stopped,tail) ← parseStopped rest
  pure (⟨round,history,stopped,phase⟩,tail)

@[simp] theorem parse_encode (q : Query) (tail : Message) :
    parse (q.encode ++ tail) = some (q,tail) := by
  cases q
  simp [parse,encode,List.append_assoc]

/-- The serialized query determines all of its public fields. -/
theorem encode_injective : Function.Injective encode := by
  intro q r same
  have decoded := congrArg (fun bytes => parse (bytes ++ [])) same
  exact congrArg Prod.fst (Option.some.inj (by simpa only [parse_encode] using decoded))

end Query
end OwfCommit.AdaptiveVerifierQuery
