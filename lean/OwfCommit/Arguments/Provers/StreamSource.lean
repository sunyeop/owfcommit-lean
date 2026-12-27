import OwfCommit.Arguments.Provers.StreamRounds
import OwfCommit.Arguments.Provers.OnlineSchedule

/-! The generator and selected graph prefix run as one measured program.
The live report contains only the classical data needed for the pending edge. -/
namespace OwfCommit.NPStreamSource

open ClassicalInteraction ArgumentReduction RelationExecution ProverInstruments
open GraphInteraction HamiltonianProtocol PrefixExecution SequentialSoundness
open HeavyParentInstrument NPStreamRounds
open scoped Classical
noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open private OwfCommit.NPSelectedWire.packReport OwfCommit.NPSelectedWire.packMemory from OwfCommit.Arguments.Provers.SelectedWire
open private OwfCommit.ProverInstruments.pack from OwfCommit.Arguments.Graph.ProverInstruments
open private OwfCommit.NPOnlineSchedule.select_pick OwfCommit.NPOnlineSchedule.atPick from OwfCommit.Arguments.Provers.OnlineSchedule
open private OwfCommit.NPGenerator.Generator.workspace from OwfCommit.Arguments.Provers.Generator

/-- The classical controller can resume this precise graph edge using the
quantum register left by the measured source. -/
structure Frame (C : Type) where
  statement : Message
  graph : GraphInstance
  repetition : ℕ
  edge : Edge graph.vertices
  earlier : Commitments graph.vertices
  remaining : List (Edge graph.vertices)
  control : C

abbrev Output (C : Type) := Option (Frame C × ((d : ℕ) × State d))

def readout {C : Type} {d : ℕ} (out : Option (Frame C) × State d) : Output C :=
  read (fun f σ => (f,⟨d,σ⟩)) out

variable {K : ReductionModel} {R : Relation} (U : Family R) (D : WitnessPreservingReduction K R)
  (A : U.Program) (P : BitProtocol) (n : ℕ)

local notation "Ctrl" => U.Control A n
local notation "Mem" => U.machines.Memory A n

def fromCheckpoint (q : NPPreEdge.Checkpoint U D A n) : Frame Ctrl × ((d : ℕ) × State d) :=
  (⟨q.statement,q.graph,q.repetition,q.edge,q.earlier,q.remaining,q.control⟩,⟨q.dim,q.state⟩)

/-- The report supplies the graph data needed for the real external send.
The current native control selects the action on the running register. -/
def send {d : ℕ} (f : Frame Ctrl) (t : Transcript) (control : Ctrl) : Action Ctrl d :=
  (U.circuits A P n f.statement f.graph d).send f.repetition f.edge f.earlier t control

theorem send_checkpoint (q : NPPreEdge.Checkpoint U D A n) (j : ℕ) (t : Transcript) (c : Ctrl) :
    (NPPreEdge.edgeCircuit U D A P n q).send j t c =
      send U A P n (fromCheckpoint U D A n q).1 t c := rfl

private def packMemory {d : ℕ} (s : Ctrl × State d) : Mem := ⟨d,s⟩

private theorem round_packed (x : Message) (G : GraphInstance) {d : ℕ} (j : ℕ)
    (s : Ctrl × State d) :
    (U.machines.prover A P n x G).round P n (WireSoundness.verifier P n G) j (packMemory U A n s) =
      (((U.circuits A P n x G d).toProver).round P n (WireSoundness.verifier P n G) j s).map
        (Option.map (packMemory U A n)) := by
  have packed : (U.machines.prover A P n x G).commit P n j (packMemory U A n s) =
      (((U.circuits A P n x G d).toProver).commit P n j s).map
        (OwfCommit.NPSelectedWire.packReport U A n) := NPSelectedWire.commit_packed U A P n x G j s
  rw [Prover.round,Prover.round,packed,PMF.bind_map,PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext out
  rcases out with _ | ⟨t,c,σ⟩
  · simp [Function.comp_apply,OwfCommit.NPSelectedWire.packReport,
      Prover.openRound,PMF.pure_map]
  · simp only [Function.comp_apply,OwfCommit.NPSelectedWire.packReport,Option.map_some,PMF.map_bind,Prover.openRound]
    apply congrArg (PMF.bind _)
    funext b
    change ((((U.circuits A P n x G d).answer j t b c).run σ).map _).map _ = _
    rw [PMF.map_comp,PMF.map_comp]
    apply congrArg (PMF.map · _)
    funext ans
    rcases ans with _ | ⟨word,c',σ'⟩
    · rfl
    · by_cases accepted : WireSoundness.verifier P n G t b word = true <;>
        simp [Function.comp_apply,OwfCommit.ProverInstruments.pack,accepted,packMemory,
          OwfCommit.NPSelectedWire.packMemory]

private def initialState (w : Workspace) : State w.dim := ⟨w.density,w.positive,w.normalized⟩

private def fixedProcess (x : Message) (w : Workspace) : Process (Ctrl × State w.dim) :=
  let G := D.target n x
  (U.circuits A P n x G w.dim).toProver.process P n (WireSoundness.verifier P n G)
    (PMF.pure (U.start A n x G,initialState w))

private theorem prefix_packed (sample : FalseSample R) (j : ℕ) :
    (U.machines.sampleRun D WireSoundness.verifier A P n sample).run j =
      ((fixedProcess U D A P n sample.statement sample.prover).run j).map
        (Option.map (packMemory U A n)) := by
  induction j with
  | zero => simp [Process.run,fixedProcess,GraphInteraction.Machines.sampleRun,
      GraphInteraction.Machines.execution,Prover.process,ProverInstruments.Family.machines,
      initialState,packMemory,PMF.pure_map]
  | succ j ih =>
    rw [Process.run,Process.run,ih,PMF.bind_map,PMF.map_bind]
    apply congrArg (PMF.bind _)
    funext prior
    rcases prior with _ | s
    · simp [Function.comp_apply,Process.advance,PMF.pure_map]
    · exact round_packed U A P n sample.statement (D.target n sample.statement) j s

/-- Simulate the strict prefix of the chosen commitment list, leaving the
designated edge and the remaining native circuit as classical data. -/
def earlier {d : ℕ} (x : Message) (slot j : ℕ) (c : Ctrl) : Program (Option (Frame Ctrl)) d :=
  let G := D.target n x
  match (edgeOrder G.vertices)[slot]? with
  | none => Program.pure none d
  | some e => relabel (edges (U.circuits A P n x G d) P n j ((edgeOrder G.vertices).take slot) (fun _ => []) c)
      (Option.map fun (t,c') => ⟨x,G,j,e,t,(edgeOrder G.vertices).drop (slot+1),c'⟩)

private theorem earlier_law (sample : FalseSample R) (slot j : ℕ) {d : ℕ} (c : Ctrl) (ρ : State d) :
    ((earlier U D A P n sample.statement slot j c).run ρ).map readout =
      (NPPreEdge.localPrior U D A P n sample slot j (packMemory U A n (c,ρ))).map
        (Option.map (fromCheckpoint U D A n)) := by
  cases hit : (edgeOrder (D.target n sample.statement).vertices)[slot]? with
  | none => simp [earlier,NPPreEdge.localPrior,packMemory,hit,Program.run_pure,PMF.pure_map,readout,
      NPStreamRounds.read]
  | some e =>
    simp only [earlier,NPPreEdge.localPrior,packMemory,hit, relabel_run, PMF.map_comp]
    rw [← edges_law,PMF.map_comp]
    apply congrArg (PMF.map · _)
    funext out
    rcases out with ⟨_ | ⟨t,c'⟩, σ⟩ <;> rfl

private def chosen {d : ℕ} (x : Message) (slot j : ℕ) : Program (Option (Frame Ctrl)) d :=
  let G := D.target n x
  bindLive (runRounds (U.circuits A P n x G d) P n (WireSoundness.verifier P n G) (U.start A n x G) j)
    (earlier U D A P n x slot j)

private theorem chosen_law (sample : FalseSample R) (slot j : ℕ) :
    ((chosen U D A P n sample.statement slot j).run (initialState sample.prover)).map readout =
      ((U.machines.sampleRun D WireSoundness.verifier A P n sample).run j).bind (fun prior =>
        prior.elim (PMF.pure none) (fun s => (NPPreEdge.localPrior U D A P n sample slot j s).map
          (Option.map (fromCheckpoint U D A n)))) := by
  unfold chosen readout
  apply bindLive_law _ _ (fun c σ => packMemory U A n (c,σ))
  · rw [prefix_packed]
    unfold fixedProcess
    rw [← prefix_law, PMF.map_comp]
    apply congrArg (PMF.map · _)
    funext out
    rcases out with ⟨_ | c,σ⟩ <;> rfl
  · exact earlier_law U D A P n sample slot j

private def branch {d : ℕ} (x : Message) (slot : ℕ) : Option ℕ → Program (Option (Frame Ctrl)) d
  | none => Program.pure none d
  | some j => chosen U D A P n x slot j

private def body {d : ℕ} (x : Message) (slot : ℕ) : Program (Option (Frame Ctrl)) d :=
  draw (PMF.uniformOfFintype (Bits (logSquaredRounds n)))
    (branch U D A P n x slot ∘ NPOnlineSchedule.decode (logSquaredRounds n))

private theorem body_law (sample : FalseSample R) (slot : ℕ) :
    ((body U D A P n sample.statement slot).run (initialState sample.prover)).map readout =
      (SelectedWire.select (U.machines.sampleRun D WireSoundness.verifier A P n sample)
        (PMF.pure none) (NPPreEdge.localPrior U D A P n sample slot) (logSquaredRounds n)).map
          (Option.map (fromCheckpoint U D A n)) := by
  let value := fun o => ((branch U D A P n sample.statement slot o).run (initialState sample.prover)).map readout
  rw [body,draw_law,PMF.map_bind,OwfCommit.NPOnlineSchedule.select_pick,PMF.map_bind]
  change (PMF.uniformOfFintype _).bind (value ∘ _) = _
  rw [← PMF.bind_map, NPOnlineSchedule.pick_tape]
  apply congrArg (PMF.bind _)
  funext o
  rcases o with _ | j
  · simp [value,branch,OwfCommit.NPOnlineSchedule.atPick,Program.run_pure,PMF.pure_map,readout,
      NPStreamRounds.read]
  · rw [show value (some j) = _ from chosen_law U D A P n sample slot j]
    simp only [OwfCommit.NPOnlineSchedule.atPick,PMF.map_bind]
    apply congrArg (PMF.bind _)
    funext prior
    cases prior <;> simp [PMF.pure_map]

variable (gens : U.Program → ℕ → NPGenerator.Generator R)

/-- One measured source for the fixed public slot. All branches operate
on the generator's actual quantum register. -/
def program (slot : ℕ) : Program (Option (Frame Ctrl)) (gens A n).memory :=
  (gens A n).program.continueWith fun word => body U D A P n (NPGenerator.statement word) slot

/-- Forget the falsity proof in the old checkpoint law and keep the
conditional state, control and all graph data needed at the external edge. -/
theorem program_law (slot : ℕ) :
    ((program U D A P n gens slot).run (gens A n).initial).map readout =
      (NPPreEdge.prior (NPGenerator.install U gens) D A P n slot).map
        (Option.map (fromCheckpoint (NPGenerator.install U gens) D A n)) := by
  let execute := fun z : Message × Workspace =>
    ((body U D A P n z.1 slot).run (initialState z.2)).map readout
  rw [program, Program.run_continueWith, PMF.map_bind, NPPreEdge.prior, PMF.map_bind]
  change ((gens A n).program.run (gens A n).initial).bind
    (execute ∘ fun out => (NPGenerator.statement out.1,OwfCommit.NPGenerator.Generator.workspace out.2)) = _
  rw [← PMF.bind_map, ← (gens A n).joint_law, PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext sample
  exact body_law (NPGenerator.install U gens) D A P n sample slot

end
end OwfCommit.NPStreamSource
