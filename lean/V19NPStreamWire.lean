import V19NPStreamControl

/-! The measured generator, selected external commitment and remaining graph edges
run on one prover register. Their joint law agrees with the live selected-wire
experiment, including aborted executions. -/
namespace OwfCommit.V19NPStreamWire
open ClassicalInteraction ArgumentReduction RelationExecution ProverInstruments GraphInteraction
open HamiltonianProtocol NativeSenderOpening V19NPStreamSource V19HeavyParentInstrument
open ProverResponseLaw (Prepared)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
open private OwfCommit.V19NPSelectedWire.reportLive from V19NPSelectedWire

variable {K : ReductionModel} {R : Relation} (U : Family R) (D : WitnessPreservingReduction K R)
  (A : U.Program) (P : BitProtocol) (n : ℕ)
local notation "Ctrl" => U.Control A n
local notation "Prepared₀" => Prepared (U.machines.Memory A n) P n

/-- The receiver has already returned the transcript of the selected edge.
Execute only the edges following it, starting with the retained control. -/
def suffix {d : ℕ} (f : Frame Ctrl) (t : Transcript) :
    Program (Option (Commitments f.graph.vertices × Ctrl)) d :=
  V19NPStreamRounds.edges (U.circuits A P n f.statement f.graph d) P n f.repetition
    f.remaining (Function.update f.earlier f.edge t) f.control

def finish {d : ℕ} (f : Frame Ctrl) (t : Transcript) (ρ : State d) : PMF (Option Prepared₀) :=
  ((suffix U A P n f t).run ρ).map (V19NPStreamRounds.read fun (row,c) σ =>
    .live f.statement f.graph f.repetition row ⟨d,c,σ⟩)

private theorem finish_eq {d : ℕ} (f : Frame Ctrl) (t : Transcript) (ρ : State d) :
    finish U A P n f t ρ =
      (((U.circuits A P n f.statement f.graph d).toProver.commitEdges P n f.repetition f.remaining
          (Function.update f.earlier f.edge t) (f.control,ρ))).map
        (OwfCommit.V19NPSelectedWire.reportLive U A P n f.statement f.graph f.repetition) := by
  rw [← V19NPStreamRounds.edges_law,PMF.map_comp]
  apply congrArg (PMF.map · _)
  funext ⟨o,τ⟩
  rcases o with _ | ⟨row,c⟩ <;> rfl

variable (valid : PublicStop.Rule)
private def resume : Output Ctrl → PMF (Option Prepared₀)
  | none => PMF.pure none
  | some (f,⟨_,ρ⟩) =>
    (run (V19NPStreamSender.localSender ρ (V19NPStreamControl.send U A P n) f) P n (valid.valid n)).bind
      (fun o => o.elim (PMF.pure none) fun p => finish U A P n p.control p.transcript p.state)

private theorem resume_checkpoint (q : Option (V19NPPreEdge.Checkpoint U D A n)) :
    resume U A P n valid (q.map (fromCheckpoint U D A n)) = V19NPPreEdge.resume U D A P n valid q := by
  cases q with
  | none => rfl
  | some q =>
    let B := V19NPPreEdge.edgeCircuit U D A P n q
    change ((process (V19NPStreamControl.localSender U D A P n q) P n (valid.valid n)).run (P.rounds n)).bind _ = _
    rw [V19NPStreamControl.run_eq,PMF.bind_map,V19NPPreEdge.resume,PMF.map_bind]
    apply congrArg (PMF.bind ((process B P n (valid.valid n)).run (P.rounds n)))
    funext out
    rcases out with _ | p
    · change PMF.pure none = (PMF.pure none).map _
      rw [PMF.pure_map]
      rfl
    · exact finish_eq U A P n _ _ _

variable {d : ℕ} (boot : Program (Option (V19NPStreamSource.Frame (U.Control A n))) d) (initial : State d)

def experiment : PMF (Option Prepared₀) :=
  (run (V19NPStreamSender.circuit boot initial (V19NPStreamControl.send U A P n)) P n (valid.valid n)).bind (fun o => o.elim (PMF.pure none) fun p =>
    p.control.elim (PMF.pure none) fun f => finish U A P n f p.transcript p.state)

private theorem experiment_eq (positive : 0 < P.rounds n) :
    experiment U A P n valid boot initial =
      ((boot.run initial).map readout).bind (resume U A P n valid) := by
  unfold experiment
  rw [V19NPStreamSender.run_eq _ _ _ _ _ _ positive,PMF.bind_bind,PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext ⟨o,ρ⟩
  rcases o with _ | f
  · exact PMF.pure_bind _ _
  · change ((_ : PMF _).map _).bind _ = (run _ P n (valid.valid n)).bind _
    rw [PMF.bind_map]
    apply congrArg (PMF.bind _)
    funext v
    cases v <;> rfl

variable (gens : U.Program → ℕ → V19NPGenerator.Generator R) (slot : ℕ)

def circuit := V19NPStreamSender.circuit (program U D A P n gens slot) (gens A n).initial
  (V19NPStreamControl.send U A P n)

/-- All quantum sends and suffix operations use the same register as the generator. -/
theorem memory_eq : (circuit U D A P n gens slot).memory = (gens A n).memory := rfl

def selected : PMF (Option Prepared₀) :=
  (run (circuit U D A P n gens slot) P n (valid.valid n)).bind (fun o =>
    o.elim (PMF.pure none) fun p => p.control.elim (PMF.pure none) fun f =>
      finish U A P n f p.transcript p.state)

private theorem selected_bind (positive : 0 < P.rounds n) :
    selected U D A P n valid gens slot =
      (((program U D A P n gens slot).run (gens A n).initial).map readout).bind (resume U A P n valid) := by
  exact experiment_eq U A P n valid _ _ positive

/-- Exact joint live-output law for one actual receiver interaction. Both
abort and the original fallback are read as rejection. -/
theorem selected_law (positive : 0 < P.rounds n) :
    selected U D A P n valid gens slot =
      (V19NPSelectedWire.selected (V19NPGenerator.install U gens) D A P n valid slot).map
        V19NPPreEdge.forgetLive := by
  rw [selected_bind U D A P n valid gens slot positive,program_law,PMF.bind_map,V19NPPreEdge.selected_eq]
  apply congrArg (PMF.bind _)
  funext q
  let I := V19NPGenerator.install U gens
  trans resume I A P n valid (q.map (fromCheckpoint I D A n))
  · cases q <;> rfl
  · exact resume_checkpoint I D A P n valid q

variable (width : ∀ A, ∃ C k : ℕ, ∀ n, (gens A n).width ≤ C*(n+1)^k)

local notation "bits" => V19NPGenerator.coinCount U gens D width A n
local notation "count" => V19NPGenerator.slots U gens D width A n

/-- Sample the public slot on the generator register before its first send. -/
def uniformProgram : Program (Option (Frame Ctrl)) (gens A n).memory :=
  V19NPStreamRounds.draw (PMF.uniformOfFintype (Bits bits))
    (fun r => program U D A P n gens (PermutationDecoder.binary bits r).val)

def uniformCircuit : Circuit :=
  V19NPStreamSender.circuit (uniformProgram U D A P n gens width) (gens A n).initial
    (V19NPStreamControl.send U A P n)

theorem uniform_memory : (uniformCircuit U D A P n gens width).memory = (gens A n).memory := rfl

/-- Averaging the selected edge needs fresh random bits and a single
prover register. The selected edge remains in the reported frame. -/
theorem uniform_law (positive : 0 < P.rounds n) :
    letI : NeZero count := ⟨(V19NPGenerator.slots_pos U gens D width A n).ne'⟩
    experiment U A P n valid (uniformProgram U D A P n gens width) (gens A n).initial =
      (PMF.uniformOfFintype (Fin count)).bind
        (fun e => (V19NPSelectedWire.selected (V19NPGenerator.install U gens) D A P n valid e.val).map
          V19NPPreEdge.forgetLive) := by
  let ν (s : Fin (2^bits)) := selected U D A P n valid gens s.val
  rw [experiment_eq U A P n valid (uniformProgram U D A P n gens width) (gens A n).initial positive]
  simp only [uniformProgram,V19NPStreamRounds.draw_law,PMF.map_bind,PMF.bind_bind]
  calc
    _ = (PMF.uniformOfFintype (Bits bits)).bind (ν ∘ PermutationDecoder.binary bits) :=
      congrArg (PMF.bind _) (funext fun r => (selected_bind U D A P n valid gens _ positive).symm)
    _ = ((PMF.uniformOfFintype (Bits bits)).map (PermutationDecoder.binary bits)).bind ν :=
      (PMF.bind_map _ _ _).symm
    _ = _ := by
      rw [V19NPGenerator.uniform_slot]
      apply congrArg (PMF.bind _)
      funext e
      exact selected_law U D A P n valid gens e.val positive

end
end OwfCommit.V19NPStreamWire
