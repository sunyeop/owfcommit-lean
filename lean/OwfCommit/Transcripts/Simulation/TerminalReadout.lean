import OwfCommit.Transcripts.Simulation.TerminalCapacity

/-!
# Exact readout from the fixed terminal register

The terminal register and its decoder recover every finite statistic of
the real chronological transcript, including the law of the original
complete register. Reference coordinates are preserved sector by sector.
-/
namespace OwfCommit.TranscriptBridge.Terminal
open ClassicalInteraction GuessCircuitCost MatrixGuess VerifiedSimulation
open HamiltonianProtocol SequentialSoundness RelationExecution ArgumentReduction
open OutputChannel CompiledViews
open TranscriptBuffer (Presentation Processor Register)
open HonestImplementationTiming (Protocol)
open CircuitModel (Interface)
open AdaptiveVerifierProgram (History)
open AdaptiveVerifierQuery (Query)
open AdaptiveVerifierTree (cycleMessage fullMessage)
open CircuitModel.NandVerifier.Reach (phaseLimit request_length delivery_length
  cycle_length full_length)
open VerifierQuerySize (traceLimit)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 630000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false

/-- A superset of all last calls. This definition asks for no proof of
actual occurrence or nonzero probability and allows all private states. -/
def Closing (A : Interface) (J : Round) (P : BitProtocol) (U : ℕ) (q : Query) : Prop :=
  ∃ H : History J.h, TranscriptBuffer.Edge.Saved A J P U H ∧
    (q = AdaptiveVerifierProgram.request J H .abort ∨
     ∃ (C : Cycle J.h) (z : CycleTapes P J.n C),
       q = AdaptiveVerifierProgram.request J H (.deliver (cycleMessage P J C z H)) ∨
       ∃ π, q = AdaptiveVerifierProgram.request J H (.deliver (fullMessage P J π C z H)))

theorem Closing.bound {A : Interface} {J : Round} {P : BitProtocol} {U : ℕ} {q : Query}
    (h : Closing A J P U q) (E : Protocol P) :
    Final q ∧ q.encode.length ≤ Reach.budget A J E U := by
  obtain ⟨H,saved,eq⟩ := h
  have lim : Limited J.h H.stopped := fun i w e => (saved.failure i w e).1
  let ph := phaseLimit J U (traceLimit U (A.cap J.n) (P.rounds J.n))
    (TranscriptBuffer.Trial.limit A J E U)
  have low : 2 ≤ ph := by unfold ph phaseLimit; omega
  have sent (y : Message) (le : y.length ≤ TranscriptBuffer.Trial.limit A J E U) :
      let z := AdaptiveVerifierProgram.request J H (.deliver y)
      Final z ∧ z.encode.length ≤ Reach.budget A J E U :=
    ⟨⟨lim,Or.inr ⟨y,rfl⟩⟩,request_length (J := J) (p := .deliver y) saved
      (delivery_length le J _ _)⟩
  rcases eq with rfl | ⟨C,z,rfl | ⟨π,rfl⟩⟩
  · exact ⟨⟨lim,Or.inl rfl⟩,request_length (J := J) (p := .abort) saved low⟩
  · exact sent _ (cycle_length E (J := J) saved C z)
  · exact sent _ (full_length E (J := J) saved π C z)

namespace Complete
variable {K R} {D : WitnessPreservingReduction K R} {A : NativePrograms} {V : A.Verifier}
  {S : Presentation A V} {P : BitProtocol} {E : Protocol P} {U : ℕ → ℕ}
  {W : Writer} {H : Processor} {n B : ℕ} {X : TrueSample R}
  (proof : Complete S E D W H n X B U)

include proof

theorem process (i : Fin (logSquaredRounds n)) {q : Query}
    (closing : let Y := lifted D A V n X
               let J : Round := ⟨n,Y.vertices,Y.graph,Y.privateDim,i⟩
               Closing (S.atRound J) J P (U n) q) :
    q.encode.length ≤ B ∧ W.charge B B q.encode ≤ W.perPacket B ∧
    TranscriptBuffer.decode (W.transform q.encode) = some (read q) ∧
    ∀ a : Register B, W.step B B q.encode a = feed (TranscriptBuffer.update B) a (read q) := by
  obtain ⟨final,le⟩ := closing.bound E
  have fit := le.trans (proof.packets i)
  exact ⟨fit,W.charge_bound fit B,by rw [W.accurate q final,TranscriptBuffer.decode_encode],
    W.step_final final fit B⟩

local notation "σ" => state S P (W.step B B) n D X (TranscriptBuffer.start B)

theorem joint :
    (TranscriptBuffer.views D A V P n X B).state false = jointToOperator σ := by
  rw [← proof.result]
  exact source_real ..

theorem occupied (b : Register B) (nz : sector b b σ ≠ 0) :
    ∃ es, H.execute B es = b ∧ H.readAll B b = some es ∧
      (TranscriptBuffer.encode es).length ≤ B ∧ H.total B es ≤ H.budget B := by
  rw [← proof.result] at nz
  exact proof.readout.occupied b nz

theorem replay {m : ℕ} (δ : Update m) (a : Fin m) :
    sourceReal D A V P n X δ a =
      ∑ b : Register B, attach (feed δ a ((H.log B).decode b)) (sector b b σ) := by
  rw [← proof.result]
  exact TranscriptBuffer.replay D A V P n X B (H.reads B) proof.readout.bounded δ a

theorem toFull :
    let L := logFor A V P n D X
    let f (b : Register B) := feed L.update L.initial ((H.log B).decode b)
    (withReference (TranscriptBuffer.relabel X.privateDim f) X.referenceDim).apply (jointToOperator σ) =
      (fullViews A V P n D X).state false := by
  rw [← proof.joint]
  exact proof.readout.toFull

theorem marginal :
    (withReference (discard X.privateDim (2^(B+2))) X.referenceDim).apply (jointToOperator σ) =
      ((model D (SampledHonest.programsWith A A.canonicalDilation).schedule.model).views
        P V V n X).state false := by
  rw [← proof.joint]
  exact TranscriptBuffer.marginal D A V P n X B

end Complete
end
end OwfCommit.TranscriptBridge.Terminal
