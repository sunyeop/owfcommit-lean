import OwfCommit.Transcripts.Simulation.Readout
import OwfCommit.Transcripts.Simulation.Rounds

/-!
# Source-level real and simulated views with a separate transcript

Use the original statement register and reduction. Log only in the graph
interaction and discard precisely the temporary statement register after
that interaction. Both the private output and the classical register are
compared jointly with the reference.
-/
namespace OwfCommit.TranscriptBridge
open ClassicalInteraction Matrix HamiltonianProtocol VerifiedSimulation
open RelationExecution ArgumentReduction OutputChannel CompiledViews
open scoped ComplexOrder ENNReal Kronecker
noncomputable section
set_option maxHeartbeats 220000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false

variable {K R} (D : WitnessPreservingReduction K R)
  (A : NativePrograms) (V : A.Verifier) (P : BitProtocol) (n : ℕ) (X : TrueSample R)
  {m : ℕ} (δ : Update m) (a : Fin m)

abbrev lifted := RelationEncoding.graphInput D (encoding A.Verifier) V n X

/-- A single deterministic choice of the finite-dimensional rewind,
followed by measurement of the log and removal of the statement register. -/
def sourceViews : ReceiverViews :=
  Channel.mapViews (raw A V P n (lifted D A V n X) δ a)
    (withReference (keep X.privateDim (StatementRegister.width X.statement) m) X.referenceDim)

/-- Joint coordinates of the source-level real branch. -/
def sourceReal : JointOperator (X.privateDim*m) X.referenceDim :=
  returned (d := X.privateDim) (w := StatementRegister.width X.statement)
    (output A V P n (lifted D A V n X) δ a)

/-- Joint coordinates of either output branch. -/
def sourceState (b : Bool) : JointOperator (X.privateDim*m) X.referenceDim :=
  returned (d := X.privateDim) (w := StatementRegister.width X.statement)
    (((raw A V P n (lifted D A V n X) δ a).state b).submatrix finProdFinEquiv finProdFinEquiv)

theorem source_state (b : Bool) :
    (sourceViews D A V P n X δ a).state b =
      jointToOperator (sourceState D A V P n X δ a b) := by
  let σ : JointOperator ((X.privateDim*StatementRegister.width X.statement)*m) X.referenceDim :=
    ((raw A V P n (lifted D A V n X) δ a).state b).submatrix finProdFinEquiv finProdFinEquiv
  have h : jointToOperator σ = (raw A V P n (lifted D A V n X) δ a).state b := by
    ext i j : 1
    simp only [jointToOperator,σ, Matrix.submatrix_apply,Equiv.apply_symm_apply]
  exact (congrArg ((withReference (keep X.privateDim (StatementRegister.width X.statement) m)
    X.referenceDim).apply) h.symm).trans (keep_apply σ)

/-- In both real and simulated outputs, distinct classical log values have
zero off-diagonal blocks, including all reference coordinates. -/
theorem source_classical (b : Bool) : ClassicalLog (sourceState D A V P n X δ a b) :=
  returned_classical _

theorem source_real :
    (sourceViews D A V P n X δ a).state false =
      jointToOperator (sourceReal D A V P n X δ a) := by
  change (withReference (keep X.privateDim (StatementRegister.width X.statement) m)
    X.referenceDim).apply ((raw A V P n (lifted D A V n X) δ a).state false) = _
  rw [raw_real]
  exact keep_apply _

/-- A witness-free implementation at the level of finite channels. -/
def simulate (x : Message) (p r : ℕ) (ρ : JointOperator p r)
    (δ : Update m) (a : Fin m) : Operator ((p*m)*r) :=
  let B := programs A
  let g := D.target n x
  let e := p * StatementRegister.width x
  let J := embed x p ⊗ₖ (1 : Operator r)
  let S := (SampledHonest.programsWith B B.canonicalDilation).schedule.model.simulated
    (observed A V e δ) P n g.vertices g.graph (e*m)
  (withReference (keep p (StatementRegister.width x) m) r).apply
      (jointToOperator (S.branch () (attach a (J * ρ * Jᴴ))))

theorem source_simulated :
    (sourceViews D A V P n X δ a).state true =
      simulate D A V P n X.statement X.privateDim X.referenceDim X.initial δ a := rfl

/-- Exact marginal equality against the source presentation. The choice of
the simulator here is immaterial because this is the real arm. -/
theorem source_marginal :
    (withReference (discard X.privateDim m) X.referenceDim).apply
        ((sourceViews D A V P n X δ a).state false) =
    ((model D (SampledHonest.programsWith A A.canonicalDilation).schedule.model).views
      P V V n X).state false := by
  let Y := lifted D A V n X
  rw [source_real,← forget_discard,sourceReal,forget_returned,(output_law A V P n Y δ a).1]
  exact (forget_discard (d := X.privateDim) (m := StatementRegister.width X.statement)
    ((real A V P n Y.vertices Y.graph Y.witness Y.privateDim).branch () Y.initial)).trans
      (CompiledViews.output D P (SampledHonest.programsWith A A.canonicalDilation).schedule.model
        V V n X false).symm

variable {P}

/-- One negligible function applies to all finite log widths, updates,
initial labels, verifiers, statements, witnesses and entangled inputs
within the specified statement-length bound. -/
theorem source_bound {B : SenderSemantics} (hide : StatisticallyHiding B.execution P)
    (C k : ℕ) : ∃ ε : ℕ → ℝ≥0∞, Negligible ε ∧
      ∀ (A : NativePrograms) (V : A.Verifier) (n : ℕ) (X : TrueSample R),
        X.statement.length ≤ C * (n+1)^k → ∀ m (δ : Update m) (a : Fin m),
          (sourceViews D A V P n X δ a).traceDistance ≤ ε n := by
  obtain ⟨M,l,cap⟩ := D.target_polynomial_on_bound C k
  obtain ⟨ε,negl,bound⟩ := raw_bound hide M l
  refine ⟨ε,negl,?_⟩
  intro A V n X hx m δ a
  exact (Channel.traceDistance_mapViews_le _ _).trans
    (bound A V n (lifted D A V n X) (cap n X.statement hx) m δ a)

end
end OwfCommit.TranscriptBridge
