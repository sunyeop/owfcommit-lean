import OwfCommit.Circuits.AdaptiveControl.AdaptiveVerifierProgram
import OwfCommit.Opening.OpeningSourceResponse

/-! The computational-basis readout of an emitted verifier word, including
coarse public outcomes and independent quantum reference registers. -/
namespace OwfCommit.AdaptiveVerifierBranch

open ClassicalInteraction Matrix SimulatorCost SharedOpening AdaptiveVerifierQuery
open scoped Classical Kronecker

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open private OwfCommit.InstrumentDilation.discard_slice from OwfCommit.Quantum.InstrumentDilation
open private OwfCommit.NativeResponseSectors.multiply_insert from OwfCommit.Extraction.NativeResponseSectors

/-- The physical Kraus column is the addressed word's entry from the
initialized private basis to the measured environment and output basis. -/
theorem wordKraus_entry {d e : ℕ} (W : Word d e) (i : Fin (2^W.env)) (a : Fin e) (j : Fin d) :
    MeasuredGateError.kraus e (2^W.env) W.columns i a j =
      run W.gates (finProdFinEquiv (a,i)) (W.blank j) := by
  rw [MeasuredGateError.kraus,OwfCommit.InstrumentDilation.discard_slice]
  change (run W.gates * ProverResponseLaw.insert W.blank) (finProdFinEquiv (a,i)) j = _
  rw [OwfCommit.NativeResponseSectors.multiply_insert]

def jointOutput {d e r : ℕ} (W : Word d e) (ρ : JointOperator d r) : JointOperator (e*2^W.env) r :=
  let J := W.columns ⊗ₖ (1 : Operator r)
  J * ρ * Jᴴ

def measuredRow {e w r : ℕ} (i : Fin w) (p : Fin e × Fin r) : Fin (e*w) × Fin r :=
  (finProdFinEquiv (p.1,i),p.2)

/-- Project the coherent output onto one environment ket and discard that
ket. Tensoring with an arbitrary reference commutes with taking this slice. -/
theorem fine_branch {d e r : ℕ} (W : Word d e) (i : Fin (2^W.env)) (ρ : JointOperator d r) :
    (jointOutput W ρ).submatrix (measuredRow i) (measuredRow i) =
      let K := MeasuredGateError.kraus e (2^W.env) W.columns i ⊗ₖ (1 : Operator r)
      K * ρ * Kᴴ := by
  let J := W.columns ⊗ₖ (1 : Operator r)
  let K := MeasuredGateError.kraus e (2^W.env) W.columns i ⊗ₖ (1 : Operator r)
  have entry (p : Fin e × Fin r) (q : Fin d × Fin r) : J (measuredRow i p) q = K p q := by
    change W.columns (finProdFinEquiv (p.1,i)) q.1 * (1 : Operator r) p.2 q.2 =
      MeasuredGateError.kraus e (2^W.env) W.columns i p.1 q.1 * (1 : Operator r) p.2 q.2
    rw [MeasuredGateError.kraus,OwfCommit.InstrumentDilation.discard_slice]
  change (J * ρ * Jᴴ).submatrix (measuredRow i) (measuredRow i) = K * ρ * Kᴴ
  ext p q : 1
  simp only [Matrix.submatrix_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,entry]

/-- The observer acts on a measured label. Sum the density matrices of the
labels it maps to the same public outcome. This also applies to failure. -/
def readout {Ω : Type} [DecidableEq Ω] {d e r : ℕ} (W : Word d e)
    (report : Fin (2^W.env) → Ω) (o : Ω) (ρ : JointOperator d r) : JointOperator e r :=
  ∑ i : Fin (2^W.env), if o = report i then (jointOutput W ρ).submatrix (measuredRow i) (measuredRow i) else 0

theorem readout_kraus {Ω : Type} [DecidableEq Ω] {d e r : ℕ} (W : Word d e)
    (report : Fin (2^W.env) → Ω) (o : Ω) (ρ : JointOperator d r) :
    readout W report o ρ = ∑ i : Fin (2^W.env), if o = report i then
      let K := MeasuredGateError.kraus e (2^W.env) W.columns i ⊗ₖ (1 : Operator r)
      K * ρ * Kᴴ else 0 := by
  simp only [readout,fine_branch]

section Program

open AdaptiveVerifierProgram
open private OwfCommit.OpeningSourceResponse.cast_blank from OwfCommit.Opening.OpeningSourceResponse
open private OwfCommit.SharedOpeningProgram.fromBlock from OwfCommit.Model.SharedOpeningProgram

variable (A : Program) (q : Query) (W : Word q.round.d q.round.d)

def observerInput (i : Fin (2^W.env)) : Message :=
  (true::q.encode) ++ List.ofFn ((FiniteGateSet.basis W.env).symm i)

/-- The observer sees the exact serialized query and the measured
environment bits of the loaded word. -/
theorem observer_report (i : Fin (2^W.env)) : (measure A q W).report i =
    decodeReport (observe (SenderMachine.observer A) q.round.n (observerInput q W i)).val := rfl

theorem observer_timeout (i : Fin (2^W.env))
    (bad : (SenderMachine.observer A).run q.round.n (observerInput q W i) = none) :
    (measure A q W).report i = none :=
  report_timeout (SenderMachine.observer A) q.round.n (true::q.encode) i bad

theorem loaded_blank {W : Word q.round.d q.round.d} (ready : load A q = some W) (j : Fin q.round.d) :
    W.blank j = finProdFinEquiv (j,0) := by
  unfold load SharedOpeningProgram.adaptive at ready
  cases emitted : A.gates.run q.round.n q.encode with
  | none => simp [emitted] at ready
  | some out =>
    cases parsed : GateStream.decode out.output with
    | none => simp [emitted,parsed] at ready
    | some block =>
      by_cases dim : 2^Nat.clog 2 q.round.d = q.round.d
      · by_cases fit : Nat.clog 2 q.round.d ≤ block.qubits
        · simp [emitted,parsed,dim,fit] at ready
          subst W
          exact OwfCommit.OpeningSourceResponse.cast_blank dim
            (OwfCommit.SharedOpeningProgram.fromBlock _ _ fit) (fun _ => rfl) j
        · simp [emitted,parsed,dim,fit] at ready
      · simp [emitted,dim] at ready

/-- Admission fixes the initialized private basis and measures only the
fresh environment. The original private register dimension is retained. -/
theorem loaded_kraus_entry {W : Word q.round.d q.round.d} (ready : load A q = some W)
    (i : Fin (2^W.env)) (a j : Fin q.round.d) :
    MeasuredGateError.kraus q.round.d (2^W.env) W.columns i a j =
      run W.gates (finProdFinEquiv (a,i)) (finProdFinEquiv (j,0)) := by
  rw [wordKraus_entry,loaded_blank A q ready j]

theorem measured_fine {r : ℕ} (ρ : JointOperator q.round.d r) (i : Fin (2^W.env)) :
    (measure A q W).instrument.branch i ρ =
      (jointOutput W ρ).submatrix (measuredRow i) (measuredRow i) := by
  rw [fine_branch]
  let K := extendReference q.round.d r (MeasuredGateError.kraus q.round.d (2^W.env) W.columns i)
  change (∑ _ : Fin 1, K*ρ*Kᴴ) = _
  rw [Fintype.sum_unique]
  rfl

/-- Group the actual fine measured branches by the first report field.
Multiple labels with the same public reply contribute separate terms. -/
theorem reply_readout {W : Word q.round.d q.round.d} (ready : load A q = some W)
    {r : ℕ} (ρ : JointOperator q.round.d r) (x : Option (↥(alphabet A q.round.n))) :
    (reply A q).branch x ρ = readout W (fun i => ((measure A q W).report i).map Prod.fst)
      (x.map Subtype.val) ρ := by
  rw [reply_branch A q ready]
  simp only [readout,measured_fine]
  rfl

/-- A challenge reports exactly one bit. All remaining observer results
are measured abort branches, with their conditional private memory. -/
theorem challenge_readout {W : Word q.round.d q.round.d} (ready : load A q = some W)
    {r : ℕ} (ρ : JointOperator q.round.d r) (x : Option Bool) :
    (challenge A q).branch x ρ =
      readout W (fun i => challengeBit ((measure A q W).report i)) x ρ := by
  rw [challenge_branch A q ready]
  simp only [readout,measured_fine]
  rfl

/-- The terminal gate call has one public label. Every measured
environment slice is retained in its sum. -/
theorem terminal_readout {W : Word q.round.d q.round.d} (ready : load A q = some W)
    {r : ℕ} (ρ : JointOperator q.round.d r) :
    (terminal A q).branch () ρ = readout W (fun _ => ()) () ρ := by
  rw [terminal_branch A q ready,readout_kraus]
  change (∑ i : Fin (2^W.env), let K := MeasuredGateError.kraus q.round.d (2^W.env) W.columns i ⊗ₖ
      (1 : Operator r); K*ρ*Kᴴ) = _
  simp

open private OwfCommit.ActiveVerifier.pure_branch from OwfCommit.Arguments.Verifiers.ActiveVerifier

/-- When loading fails, the live stages abort and the terminal stage
returns normally. Both preserve the incoming joint state. -/
theorem refused_readout (bad : load A q = none) {r : ℕ} (ρ : JointOperator q.round.d r)
    (replyOut : Option (↥(alphabet A q.round.n))) (challengeOut : Option Bool) :
    (reply A q).branch replyOut ρ = (if replyOut = none then ρ else 0) ∧
    (challenge A q).branch challengeOut ρ = (if challengeOut = none then ρ else 0) ∧
    (terminal A q).branch () ρ = ρ := by
  refine ⟨?_,?_,(refused A q bad ρ).2.2⟩
  · rw [reply,bad,OwfCommit.ActiveVerifier.pure_branch]
  · rw [challenge,bad,OwfCommit.ActiveVerifier.pure_branch]

end Program

end
end OwfCommit.AdaptiveVerifierBranch
