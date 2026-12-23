import V19OpeningCoinExecution
import V19UniformSender

/-! Dispatch a measured send of the graph prover from a serialized live
frame. The resulting classical packet and conditional memory come from
the same invocation of the original prover's two finite machines. -/
namespace OwfCommit.V19OpeningLiveSend
open ClassicalInteraction ArgumentReduction ProverInstruments HamiltonianProtocol
open V19NPStreamSource (Frame)
open V19SharedOpeningProgram (Query)
open V19NPRowCodec (encodeNat parseNat)
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 330000

open private OwfCommit.V19SharedOpeningProgram.Query.edgeWord OwfCommit.V19SharedOpeningProgram.Query.readEdge
  OwfCommit.V19SharedOpeningProgram.Query.readEdge_encode from V19SharedOpeningProgram

private def edgeList {h : ℕ} (es : List (Edge h)) : Message :=
  es.flatMap OwfCommit.V19SharedOpeningProgram.Query.edgeWord

private def readEdges (h : ℕ) : ℕ → Message → Option (List (Edge h) × Message)
  | 0,bits => some ([],bits)
  | k+1,bits => do
    let (e,rest) ← OwfCommit.V19SharedOpeningProgram.Query.readEdge h bits
    let (es,tail) ← readEdges h k rest
    pure (e::es,tail)

private theorem readEdges_append {h : ℕ} (es : List (Edge h)) (tail : Message) :
    readEdges h es.length (edgeList es ++ tail) = some (es,tail) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.length_cons,edgeList,List.flatMap_cons,List.append_assoc,readEdges,
      OwfCommit.V19SharedOpeningProgram.Query.readEdge_encode]
    exact (congrArg (fun result : Option (List (Edge h) × Message) =>
      result.bind fun (xs,last) => some (e::xs,last)) ih)

def graphQuery (n d : ℕ) (f : Frame Message) (t : Transcript) : Query :=
  .send n ⟨f.statement,f.graph,f.repetition,f.earlier,f.control,d⟩ f.edge t

def encode (n d : ℕ) (f : Frame Message) : Message :=
  (graphQuery n d f []).encode ++ (encodeNat f.remaining.length ++ edgeList f.remaining)

def parse (n d : ℕ) (bits : Message) : Option (Frame Message) := do
  let (.send n' row edge [],rest) ← Query.parse bits | none
  if n' != n || row.dim != d then none else
    let (k,rest) ← parseNat rest
    let (es,tail) ← readEdges row.graph.vertices k rest
    if tail = [] then some ⟨row.statement,row.graph,row.repetition,edge,row.commitments,es,row.control⟩ else none

@[simp] theorem parse_encode (n d : ℕ) (f : Frame Message) : parse n d (encode n d f) = some f := by
  cases f with
  | mk x G j e rows es c =>
    have edges : readEdges G.vertices es.length (edgeList es) = some (es,[]) := by
      simpa using readEdges_append es []
    simp [parse,encode,graphQuery,Query.parse_encode,V19NPRowCodec.parseNat_append,edges]

/-- Decode an external sender invocation and rebuild the prover's actual
query. The public slot number is already in the saved graph frame. -/
def command (n d : ℕ) (input : Message) : Option (Frame Message × Query) := do
  let .send n' _ t bits ← V19UniformSender.Query.decode input | none
  if n' != n then none else
    let frame ← parse n d bits
    pure (frame,graphQuery n d frame t)

theorem command_send (n d j : ℕ) (t : Transcript) (f : Frame Message) :
    command n d (V19UniformSender.Query.send n j t (encode n d f)).encode =
      some (f,graphQuery n d f t) := by simp [command]

variable {R : Relation} (A : V19SharedOpeningProgram.Program R) (n d : ℕ)

/-- No gate is synthesized by the forwarding step. It calls the original
finite machine on the reconstructed quantum operation's input. -/
def word (input : Message) : Option (V19SharedOpening.Word d d × Message) :=
  (command n d input).map fun (_,q) => V19SharedOpeningProgram.adaptivePhysical A.toHardware n d q

theorem word_size {input : Message} {op : V19SharedOpening.Word d d × Message} (got : word A n d input = some op) :
    op.1.env + op.1.gates.length ≤ A.gates.fuel n := by
  obtain ⟨⟨frame,q⟩,_,rfl⟩ := Option.map_eq_some_iff.mp got
  exact V19SharedOpeningProgram.adaptivePhysical_size A.toHardware n d q

noncomputable section
def execute (input : Message) (ρ : State d) : PMF (Option (Message × Message × State d)) :=
  match command n d input with
  | none => PMF.pure none
  | some (f,q) =>
    let op := V19SharedOpeningProgram.adaptivePhysical A.toHardware n d q
    ((op.1.send (V19SharedOpeningProgram.guarded A.observer) n op.2).run ρ).map
      (Option.map fun (m,c,σ) => (m,encode n d {f with control := c},σ))

open private OwfCommit.V19NPStreamControl.send_run OwfCommit.V19NPStreamControl.tagReport from V19NPStreamControl

/-- The receiver sees the same message and the updated frame describes
the same posterior quantum state, including when the adaptive word aborts. -/
theorem execute_send (P : BitProtocol) (j : ℕ) (t : Transcript) (f : Frame Message) (ρ : State d) :
    execute A n d (V19UniformSender.Query.send n j t (encode n d f)).encode ρ =
      ((V19NPStreamControl.send (V19SharedOpeningProgram.uniformFamily R) A P n j t f).run ρ).map
        (Option.map fun (m,next,σ) => (m,encode n d next,σ)) := by
  rw [execute,command_send,OwfCommit.V19NPStreamControl.send_run,PMF.map_comp]
  apply congrArg (PMF.map · ((V19NPStreamSource.send (V19SharedOpeningProgram.uniformFamily R) A P n f t f.control).run ρ))
  funext o
  rcases o with _ | ⟨m,c,σ⟩ <;> rfl

theorem execute_invalid {input : Message} (bad : command n d input = none) (ρ : State d) :
    execute A n d input ρ = PMF.pure none := by rw [execute,bad]

section External
open NativeSenderOpening
open private OwfCommit.V19NPStreamSender.tagged from V19NPStreamSender

/-- On a surviving send there is a frame to retain for the following call. -/
def packet (o : Option (Message × Option (Frame Message) × State d)) :
    Option (Message × Message × State d) :=
  o.bind fun (m,next,σ) => next.map fun f => (m,encode n d f,σ)

private theorem packet_tag (o : Option (Message × Frame Message × State d)) :
    packet n d (OwfCommit.V19NPStreamSender.tagged o) =
      o.map fun (m,f,σ) => (m,encode n d f,σ) := by cases o <;> rfl

variable (P : BitProtocol) (boot : V19HeavyParentInstrument.Program (Option (Frame Message)) d)
  (initial : State d)
local notation "sendOp" => V19NPStreamControl.send (V19SharedOpeningProgram.uniformFamily R) A P n
local notation "B" => V19NPStreamSender.circuit boot initial sendOp

theorem later (j : ℕ) (t : Transcript) (f : Frame Message) (ρ : State d) :
    (((B).send j t (some f)).run ρ).map (packet n d) =
      execute A n d (V19UniformSender.Query.send n j t (encode n d f)).encode ρ := by
  rw [V19NPStreamSender.laterSend,PMF.map_comp,execute_send A n d P]
  exact congrArg (PMF.map · _) (funext (packet_tag n d))

theorem first (j : ℕ) (t : Transcript) :
    (((B).send j t none).run initial).map (packet n d) =
      (boot.run initial).bind fun (o,σ) => o.elim (PMF.pure none) fun f =>
        execute A n d (V19UniformSender.Query.send n j t (encode n d f)).encode σ := by
  rw [V19NPStreamSender.firstSend,PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext ⟨o,σ⟩
  cases o with
  | none => simp [PMF.pure_map,packet]
  | some f =>
    simp only [Option.elim_some,PMF.map_comp]
    rw [execute_send A n d P]
    exact congrArg (PMF.map · _) (funext (packet_tag n d))

end External
end
end OwfCommit.V19OpeningLiveSend
