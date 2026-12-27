import OwfCommit.Transcripts.Encoding.Simulation
import OwfCommit.Transcripts.Encoding.Generator
import OwfCommit.Transcripts.Encoding.Capacity
import OwfCommit.Transcripts.Simulation.Compact

/-!
# Uniformly scheduled transcript readout and statistical simulation

A fixed verifier has a single polynomial capacity and a single generator
for all public sizes. They work simultaneously for every witness, private
input and reference system. This schedules the classical log operations.
It places no execution-time bound on the canonical dilation.
-/
namespace OwfCommit.TranscriptBuffer
open ClassicalInteraction VerifiedSimulation RelationExecution ArgumentReduction
open TranscriptBridge OutputChannel CompiledViews CompactReceiver
open WordAlgorithmGrowth (Poly)
open UniformWordMachine (Machine)
open scoped ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 3200
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable {K R} (D : WitnessPreservingReduction K R)
  (A : NativePrograms) (V : A.Verifier) (P : BitProtocol) (H : Processor)

/-- Input size for generating the capacity. It depends on the security
parameter, public statement and private dimension, independently of the
witness and reference. -/
def publicSize (n : ℕ) (X : TrueSample R) :=
  SourceSimulator.inputSize n X.statement X.privateDim

/-- Each occupied sector of the real buffer decodes within the stated cost.
Decoding recovers the joint state with the full record and allows replay
of any finite log update without increasing the simulation error. -/
structure Execution (n : ℕ) (X : TrueSample R) (B : ℕ) : Prop where
  bounded : Bounded D A V P n X B
  measured : sourceViews D A V P n X (H.step B) (start B) = views D A V P n X B
  occupied : ∀ b : Register B, sector b b (real D A V P n X B) ≠ 0 →
    ∃ es, H.execute B es = b ∧ H.readAll B b = some es ∧
      (encode es).length ≤ B ∧ H.total B es ≤ H.budget B
  toFull :
    let L := logFor A V P n D X
    let f (b : Register B) := feed L.update L.initial ((H.log B).decode b)
    (withReference (relabel X.privateDim f) X.referenceDim).apply
      ((views D A V P n X B).state false) = (fullViews A V P n D X).state false
  replay : ∀ m (δ : Update m) (a : Fin m),
    let f (b : Register B) := feed δ a ((H.log B).decode b)
    let result := Channel.mapViews (views D A V P n X B)
      (withReference (relabel X.privateDim f) X.referenceDim)
    result.state false = (sourceViews D A V P n X δ a).state false ∧
      result.traceDistance ≤ (views D A V P n X B).traceDistance

theorem execution {n : ℕ} {X : TrueSample R} {B : ℕ}
    (h : Bounded D A V P n X B) : Execution D A V P H n X B where
  bounded := h
  measured := H.measured D A V P n X B
  occupied := H.occupied D A V P n X B h
  toFull := to_full D A V P n X B (H.reads B) h
  replay := fun _ => H.postprocess D A V P n X B h

/-- For a fixed verifier, one machine generates the capacity and processor
layout at every public input size. Generation and all classical log
operations together have polynomial cost. -/
def Scheduled : Prop :=
  ∃ (c k : ℕ) (M : Machine), H.Generates c k M ∧
    Poly id (fun s => M.fuel s + H.budget (width c k s)) ∧
    ∀ n (X : TrueSample R), Execution D A V P H n X (width c k (publicSize n X))

theorem schedule (cap : Capacity D A P) : Scheduled D A V P H := by
  obtain ⟨c,k,fit⟩ := cap V
  obtain ⟨M,emit⟩ := H.generate c k
  exact ⟨c,k,M,emit,H.cost c k M,fun n X => execution D A V P H (fit n X)⟩

variable {Hs Ms : ℕ → Type} (F : ∀ n, Codec (Hs n)) (L : ∀ n, Incoming (Hs n) (Ms n))
  (N : CompactVerifier.Programs Hs Ms)
  (rounds : SZKApproximateRepeats.RoundFamily (N.toWire F L))
local notation "A₀" => N.toWire F L
local notation "W₀" => model D (N.approxSchedule F L rounds).model

/-- The statistical simulation and exact real marginal hold at every
capacity, even on overflow. At the generated capacity every real record
fits and can be read back in polynomial time. -/
structure Buffers : Prop where
  statistical : ∀ C k, ∃ ε : ℕ → ℝ≥0∞, Negligible ε ∧
    ∀ (v : N.Verifier) n (X : TrueSample R), X.statement.length ≤ C * (n+1)^k →
      ∀ B, (views D A₀ v P n X B).traceDistance ≤ ε n
  simulated : ∀ (v : N.Verifier) n (X : TrueSample R) B,
    (views D A₀ v P n X B).state true =
      simulate D A₀ v P n X.statement X.privateDim X.referenceDim X.initial (update B) (start B)
  marginal : ∀ (v : N.Verifier) n (X : TrueSample R) B,
    (withReference (discard X.privateDim (2^(B+2))) X.referenceDim).apply
      ((views D A₀ v P n X B).state false) = ((W₀).views P v v n X).state false
  scheduled : ∀ v : N.Verifier, Scheduled D A₀ v P H

theorem buffers {U : SenderSemantics} (hide : StatisticallyHiding U.execution P)
    (cap : Capacity D A₀ P) : Buffers D P H F L N rounds := by
  refine {
    statistical := ?_
    simulated := fun v n X B => simulated D A₀ v P n X B
    marginal := fun v n X B => compact_marginal D F L N rounds P v n X (update B) (start B)
    scheduled := fun v => schedule D A₀ v P H cap }
  intro C k
  obtain ⟨ε,small,h⟩ := bound D hide C k
  exact ⟨ε,small,h A₀⟩

end
end OwfCommit.TranscriptBuffer
