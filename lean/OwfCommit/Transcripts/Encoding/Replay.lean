import OwfCommit.Transcripts.Encoding.Register
import OwfCommit.Transcripts.Encoding.Channel
import OwfCommit.Transcripts.Encoding.Within
import OwfCommit.Transcripts.Simulation.Full

/-!
# Recovering the joint law from a bounded wire transcript

Recording in the buffer is always a postprocessing of the entire log.
The converse needs a size bound only for the event sequences that occur
in the measured interaction. Neither direction uses a basis prediction
hypothesis on the verifier's own output.
-/
namespace OwfCommit.TranscriptBuffer
open TranscriptBridge ClassicalInteraction Matrix VerifiedSimulation
open ArgumentReduction RelationExecution OutputChannel CompiledViews
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false

variable {d r m : ℕ} {Ω : Type} [Fintype Ω] {J : Family Ω d} {z : Ω}

/-- A successful decoding law only on sequences fitting the buffer. -/
def Reads (B : ℕ) (reader : Register B → List Event) : Prop :=
  ∀ es, (encode es).length ≤ B → reader (feed (update B) (start B) es) = es

theorem log_reads (B : ℕ) : Reads B (log B).decode := log_exact B

/-- The branch weights are kept as positive subnormalized operators.
The register can be replayed even when the statistic is not injective. -/
theorem path_replay (L : Paths J z) (B : ℕ) {reader : Register B → List Event}
    (ok : Reads B reader)
    (fit : ∀ es ∈ L.support, (encode es).length ≤ B)
    (δ : Update m) (a : Fin m) (ρ : JointOperator d r) :
    let σ := (J (2^(B+2)) (update B)).branch z (attach (start B) ρ)
    (J m δ).branch z (attach a ρ) =
      ∑ b : Register B, attach (feed δ a (reader b)) (sector b b σ) := by
  intro σ
  dsimp only [σ]
  rw [L.law,L.law]
  simp_rw [sector_sum,attach_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  let c := feed (update B) (start B) (L.events i)
  rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ _)]
  · have right : reader c = L.events i := ok _ (fit _ (L.events_mem i))
    simp only [c] at right ⊢
    simp [sector_attach,right]
  · intro b _ ne
    rw [sector_attach,ite_eq_right (fun h => ne h.1)]
    simp [attach]

variable {K R} (D : WitnessPreservingReduction K R)
  (A : NativePrograms) (V : A.Verifier) (P : BitProtocol) (n : ℕ)

/-- A sufficient public size condition, uniform over all valid witnesses,
all auxiliary states and reference systems. -/
def Covers (x : Message) (d B : ℕ) : Prop :=
  ∀ es ∈ publicSupport A V P n (D.target n x).vertices (D.target n x).graph
    (d * StatementRegister.width x), (encode es).length ≤ B

variable (X : TrueSample R) (B : ℕ)

abbrev views := sourceViews D A V P n X (update B) (start B)
abbrev real := sourceReal D A V P n X (update B) (start B)

/-- The finite-channel simulator uses the public width and the public
statement. It has no witness input. -/
theorem simulated : (views D A V P n X B).state true =
    simulate D A V P n X.statement X.privateDim X.referenceDim X.initial (update B) (start B) :=
  source_simulated ..

/-- The original verifier marginal is exact even if overflow occurs. -/
theorem marginal :
    (withReference (discard X.privateDim (2^(B+2))) X.referenceDim).apply
      ((views D A V P n X B).state false) =
    ((model D (SampledHonest.programsWith A A.canonicalDilation).schedule.model).views
      P V V n X).state false := source_marginal ..

/-- Even on overflow, the bounded record is an exact classical
postprocessing of the full log on the real arm. -/
theorem from_full :
    let L := logFor A V P n D X
    let f (i : Fin L.width) := feed (update B) (start B) (L.decode i)
    (withReference (relabel X.privateDim f) X.referenceDim).apply
      ((fullViews A V P n D X).state false) = (views D A V P n X B).state false := by
  intro L f
  unfold views
  rw [full_real,relabel_apply,source_real,TranscriptBridge.replay A V P n D X _ (update B) (start B)]

/-- The weaker semantic condition needs a bounded positive path
decomposition only for this particular graph interaction. -/
def Bounded : Prop :=
  let Y := lifted D A V n X
  Within (d := Y.privateDim) (fun m δ =>
    TranscriptBridge.real (programs A) (observed A V Y.privateDim δ)
      P n Y.vertices Y.graph Y.witness (Y.privateDim*m)) () B

theorem bounded_of_covers (cap : Covers D A V P n X.statement X.privateDim B) :
    Bounded D A V P n X B := by
  let Y := lifted D A V n X
  let L := Paths.repeated A V P n Y.vertices Y.graph Y.witness Y.privateDim
    Y.validCycle Y.containsCycle
  exact ⟨L,fun i => cap _ (covers A V P n Y.vertices Y.graph Y.privateDim Y.witness
    Y.validCycle Y.containsCycle (L.events_mem i))⟩

/-- The state reconstructed by any readout contains the original private
register and its full correlations with the reference. -/
theorem replay {reader : Register B → List Event} (ok : Reads B reader)
    (cap : Bounded D A V P n X B)
    (δ : Update m) (a : Fin m) :
    sourceReal D A V P n X δ a =
      ∑ b : Register B, attach (feed δ a (reader b)) (sector b b (real D A V P n X B)) := by
  let Y := lifted D A V n X
  obtain ⟨L,good⟩ := cap
  have fit : ∀ es ∈ L.support, (encode es).length ≤ B := by
    intro es h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact good i
  have h : output A V P n Y δ a =
      ∑ b : Register B, attach (feed δ a (reader b))
        (sector b b (output A V P n Y (update B) (start B))) :=
    path_replay L B ok fit δ a Y.initial
  unfold sourceReal
  rw [h,returned_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [returned_attach]
  change _ = attach _ (sector b b (returned (d := X.privateDim)
    (w := StatementRegister.width X.statement) (output A V P n Y (update B) (start B))))
  rw [sector_returned,ite_eq_left rfl]

/-- Replacing the table log by the online buffer is lossless on every
real execution fitting the public capacity. -/
theorem to_full {reader : Register B → List Event} (ok : Reads B reader)
    (cap : Bounded D A V P n X B) :
    let L := logFor A V P n D X
    let f (b : Register B) := feed L.update L.initial (reader b)
    (withReference (relabel X.privateDim f) X.referenceDim).apply
      ((views D A V P n X B).state false) = (fullViews A V P n D X).state false := by
  intro L f
  unfold views fullViews
  rw [source_real,source_real,relabel_apply,replay D A V P n X B ok cap L.update L.initial]

variable {P}

/-- The classical log costs B+2 bits. The finite-dimensional rewind is
used here only to establish statistical simulation, uniformly over B. -/
theorem bound {U : SenderSemantics} (hide : StatisticallyHiding U.execution P)
    (C k : ℕ) : ∃ ε : ℕ → ℝ≥0∞, Negligible ε ∧
      ∀ (A : NativePrograms) (V : A.Verifier) (n : ℕ) (X : TrueSample R),
        X.statement.length ≤ C * (n+1)^k → ∀ B, (views D A V P n X B).traceDistance ≤ ε n := by
  obtain ⟨ε,negl,h⟩ := source_bound D hide C k
  exact ⟨ε,negl,fun A V n X hx B => h A V n X hx _ (update B) (start B)⟩

end
end OwfCommit.TranscriptBuffer
