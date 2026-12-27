import OwfCommit.Circuits.Ancillas.Reach
import OwfCommit.Circuits.Ancillas.Views
import OwfCommit.Circuits.Transcript.Schedule

/-!
# Both directions on entire sessions of the commitment protocol

The reverse compiler chooses a single polynomial from the device and
the public protocol. It works for every round and cycle, every retained
dimension, every reference and every finite observer. No length bound
on queries is an extra hypothesis at this endpoint.
-/
namespace OwfCommit.FreshAncilla

open ArgumentReduction RelationExecution ClassicalInteraction VerifiedSimulation
open HamiltonianProtocol GuessCircuitCost
open CircuitModel (SameChannel)
open FrontierCircuit (Device)
open SZKApproximateRepeats (RoundFamily)
open SharedOpeningProgram (Hardware)
open TranscriptBridge (Update observed real output lifted sourceReal sourceViews
  source_real sector Decodes predictionError)
open LengthNormalization (Secure normalized)
open TargetReductionEndpoint (code)
open ProtocolConstructionEndpoint (protocol)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 710000
set_option maxRecDepth 3100

structure Realizes (P : BitProtocol) (B : Device) (A : Family) : Prop where
  silent : ∀ (J : Round) (C : Cycle J.h),
    SameChannel
      (SampledHonest.realRound Device.programs B P J.n J.h J.graph C J.d J.i)
      (SampledHonest.realRound programs A P J.n J.h J.graph C J.d J.i)
  watched : ∀ (J : Round) (C : Cycle J.h) {m : ℕ} (δ : Update m),
    SameChannel
      (SampledHonest.realRound (TranscriptBridge.programs Device.programs)
        (observed Device.programs B J.d δ) P J.n J.h J.graph C (J.d*m) J.i)
      (SampledHonest.realRound (TranscriptBridge.programs programs)
        (observed programs A J.d δ) P J.n J.h J.graph C (J.d*m) J.i)

theorem forward (P : BitProtocol) (A : Family) : Realizes P A.target A :=
  ⟨fun J C {_} ρ => (round P A J C ρ).symm,
   fun J C {_} δ => fun {_} ρ => (watch_round P A J C δ ρ).symm⟩

theorem reverse {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f) (B : Device) :
    ∃ c k, Realizes (protocol hf) B (ofDevice B c k) := by
  obtain ⟨U,p,guard⟩ := RoundScheduleTraffic.guard
    (normalized hf).secure (code hf) (normalized hf).code
  let E := HonestImplementationEndpoint.machine (normalized hf).secure (code hf) (normalized hf).code
  obtain ⟨c,k,room⟩ := TranscriptCircuit.choose_room E (.device B) p
  exact ⟨c,k,fun J C => backward_round B c k _ J E _ (guard J.n) (room J).1 C,
    fun J C {_} δ => backward_watch_round B c k _ J E _ (guard J.n) (room J).1 C δ⟩

namespace Realizes

variable {K : ReductionModel} {R : Relation} {P : BitProtocol} {A : Family} {B : Device}
  (M : Realizes P B A) (D : WitnessPreservingReduction K R)
  (S : RoundFamily InputSizedVerifier.native) (s : Device → Hardware) {m : ℕ}

include M

theorem repeated (n h : ℕ) (G : Graph h) (C : Cycle h) (d : ℕ) :
    SameChannel (real Device.programs B P n h G C d)
      (real programs A P n h G C d) :=
  SameChannel.sequence _ _ fun i => M.silent ⟨n,h,G,d,i⟩ C

theorem log (n h : ℕ) (G : Graph h) (C : Cycle h) (d : ℕ) (δ : Update m) :
    SameChannel
      (real (TranscriptBridge.programs Device.programs) (observed Device.programs B d δ)
        P n h G C (d*m))
      (real (TranscriptBridge.programs programs) (observed programs A d δ) P n h G C (d*m)) :=
  SameChannel.sequence _ _ fun i => M.watched ⟨n,h,G,d,i⟩ C δ

theorem compiled (n : ℕ) (x w : Message) (d : ℕ) :
    SameChannel ((Device.views D S s).real B P n x w d)
      ((views D S s).real A P n x w d) :=
  SameChannel.real D (U := Device.schedule S s) (V := schedule S s)
    (A := B) (B := A) P
    (fun t h g C k i => M.silent ⟨t,h,g,k,i⟩ C) n x w d

theorem views_eq (L : Hardware) (n : ℕ) (X : TrueSample R) :
    (Device.views D S s).views P B L n X = (views D S s).views P A L n X :=
  SameChannel.views (U := Device.views D S s) (V := views D S s)
    B A L L P n X (M.compiled D S s n X.statement X.witness X.privateDim)
    (fun _ => rfl)

theorem graph (n : ℕ) (Y : VerifierSimulation.TrueInput) (δ : Update m) (a : Fin m) :
    output Device.programs B P n Y δ a = output programs A P n Y δ a :=
  M.log n Y.vertices Y.graph Y.witness Y.privateDim δ (TranscriptBridge.attach a Y.initial)

variable (n : ℕ) (X : TrueSample R) (δ : Update m) (a : Fin m)

theorem source :
    sourceReal D Device.programs B P n X δ a = sourceReal D programs A P n X δ a := by
  unfold sourceReal
  rw [M.graph n (lifted D Device.programs B n X)]
  rfl

theorem joint :
    @Eq (Operator ((X.privateDim*m)*X.referenceDim))
      ((sourceViews D Device.programs B P n X δ a).state false)
      ((sourceViews D programs A P n X δ a).state false) := by
  rw [source_real D Device.programs B P n X δ a,source_real D programs A P n X δ a,
    M.source D n X δ a]

theorem measured (b : Fin m) :
    sector b b (sourceReal D Device.programs B P n X δ a) =
    sector b b (sourceReal D programs A P n X δ a) := by
  rw [M.source D n X δ a]

theorem decodes (label : Fin X.privateDim → Fin m) :
    Decodes label (sourceReal D Device.programs B P n X δ a) ↔
    Decodes label (sourceReal D programs A P n X δ a) := by
  rw [M.source D n X δ a]

theorem prediction (label : Fin X.privateDim → Fin m) :
    predictionError label (sourceReal D Device.programs B P n X δ a) =
    predictionError label (sourceReal D programs A P n X δ a) := by
  rw [M.source D n X δ a]

end Realizes
end
end OwfCommit.FreshAncilla
