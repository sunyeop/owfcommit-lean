import OwfCommit.Transcripts.Simulation.Basic

/-! Regression checks for external logging, including abort, discarded
messages, a reference system and simulation of retained registers. -/
namespace OwfCommit.TranscriptBridge.Checks
open ClassicalInteraction VerifiedSimulation RelationExecution
open ArgumentReduction OutputChannel CompiledViews
open scoped ENNReal ComplexOrder
noncomputable section
set_option maxRecDepth 3200
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

private def stop : List Event := [.exchange 0 [true] none, .abort]
private def success : List Event :=
  [.exchange 0 [true] (some [false]), .challenge (some true), .deliver [false,true]]
private def book := Log.table {stop,success}

-- The two branches have a common incoming packet but different suffixes.
example :
    book.decode (feed book.update book.initial stop) = stop ∧
    book.decode (feed book.update book.initial success) = success :=
  ⟨Log.table_correct {stop,success} (by simp),Log.table_correct {stop,success} (by simp)⟩

example {d m r : ℕ} (label : Fin d → Fin m) (σ : JointOperator (d*m) r)
    (hp : σ.PosSemidef) (cq : ClassicalLog σ) :
    Decodes label σ ↔
      (withReference (RetainedView.record label) r).apply (jointToOperator (forget σ)) =
        jointToOperator σ :=
  recovery_iff label σ hp cq

example {d r : ℕ} (ρ : JointOperator d r) (ht : ρ.trace = 1) :
    ¬ ∃ f : JointOperator d r → JointOperator (d*2) r,
      ∀ b : Fin 2, f (forget (attach b ρ)) = attach b ρ :=
  erased_bit ht

example {d m r : ℕ} (field : Fin (2 ^ CircuitSimulatorTrace.wires d) → Fin m)
    (ρ : Operator (d*r)) :
    (withReference (RetainedView.record field) r).apply
        ((CircuitSimulator.padding d r).apply ρ) =
      (padLog d m r).apply
        ((withReference (RetainedView.record (restrictField d field)) r).apply ρ) :=
  readout_padding field ρ

-- The output register may use a permutation of the designated wires.
-- The same two CNOTs work on coherent, entangled inputs.
example (pick : Fin 2 → Fin 5) :
    (Copy.circuit pick).size ≤ 2 * (10 * (5+2+1)^3) ∧
      Copy.channel pick = RetainedView.record (Copy.field pick) :=
  ⟨Copy.circuit_size pick,Copy.channel_eq pick⟩

example {d m r : ℕ} (label : Fin d → Fin m) (σ : JointOperator (d*m) r)
    (cq : ClassicalLog σ) (hp : (jointToOperator σ).PosSemidef)
    (hn : (jointToOperator σ).trace = 1) {e : ℝ} (small : predictionError label σ ≤ e)
    (T : Operator ((d*m)*r)) (ht : T.PosSemidef) (hc : (1-T).PosSemidef) :
    (T * jointToOperator σ).trace.re ≤
      (T * (withReference (RetainedView.record label) r).apply
        ((withReference (discard d m) r).apply (jointToOperator σ))).trace.re + 2 * Real.sqrt e :=
  test_prediction label σ cq hp hn ht hc small

section Source
variable {K R} (D : WitnessPreservingReduction K R) (A : NativePrograms)
  (V : A.Verifier) (P : BitProtocol) (n : ℕ) (X : TrueSample R)

-- A single saved transcript reconstructs the full joint output of
-- every finite classical online computation, even one that merges paths.
example (m : ℕ) (δ : Update m) (a : Fin m) :
    let B := logFor A V P n D X
    sourceReal D A V P n X δ a =
      ∑ b : Fin B.width,
        attach (feed δ a (B.decode b)) (sector b b (fullReal A V P n D X)) :=
  replay A V P n D X m δ a

-- The simulator and choice of log use the public statement and private
-- dimension. Neither depends on the witness in the real experiment.
example :
    let B := fullLog A V P n D X.statement X.privateDim
    (fullViews A V P n D X).state true =
      simulate D A V P n X.statement X.privateDim X.referenceDim X.initial B.update B.initial :=
  full_simulated A V P n D X

example {B : SenderSemantics} (hide : StatisticallyHiding B.execution P) (C k : ℕ) :
    ∃ ε : ℕ → ℝ≥0∞, Negligible ε ∧
      ∀ (A : NativePrograms) (V : A.Verifier) (n : ℕ) (X : TrueSample R),
        X.statement.length ≤ C * (n+1)^k → (fullViews A V P n D X).traceDistance ≤ ε n :=
  full_bound D hide C k
end Source

example {d : ℕ → ℕ} {f : FunctionFamily d}
    (hf : LengthNormalization.Secure f) (R : Relation) (hR : MachineNP.IsNP R) :
    Argument hf R := argument hf R hR

end
end OwfCommit.TranscriptBridge.Checks
