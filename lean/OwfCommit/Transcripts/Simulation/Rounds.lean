import OwfCommit.Transcripts.Simulation.Wire
import OwfCommit.Transcripts.Simulation.Bound

/-!
# Repeated logged interaction and statistical simulation

The original verifier always receives the original dimension. The extra
log belongs to the observer, and the reference is never accessed.
-/
namespace OwfCommit.TranscriptBridge
open ClassicalInteraction Matrix HamiltonianProtocol VerifiedSimulation
open VerifierSimulation SequentialSoundness SequentialVerifier
open scoped ComplexOrder ENNReal
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false

variable {d m n h r : ℕ} {P : BitProtocol}

structure Observer (A : NativePrograms) where
  verifier : A.Verifier
  base : ℕ
  width : ℕ
  update : Update width

/-- The fallback in dimensions other than `base * width` makes this
a total family. All inputs below have precisely that product dimension. -/
def programs (A : NativePrograms) : NativePrograms where
  Verifier := Observer A
  round V P n h G e i :=
    if eq : V.base * V.width = e then
      eq ▸ watch V.update (A.round V.verifier P n h G V.base i)
    else A.round V.verifier P n h G e i

def observed (A : NativePrograms) (V : A.Verifier) (d : ℕ) (δ : Update m) :
    (programs A).Verifier := Observer.mk V d m δ

theorem observed_round (A : NativePrograms) (V : A.Verifier) (d : ℕ) (δ : Update m)
    (P : BitProtocol) (n h : ℕ) (G : Graph h) (i : Fin (logSquaredRounds n)) :
    (programs A).round (observed A V d δ) P n h G (d*m) i =
      watch δ (A.round V P n h G d i) := by
  simp only [programs,observed,dite_true]

theorem observed_real (A : NativePrograms) (V : A.Verifier) (d : ℕ) (δ : Update m)
    (P : BitProtocol) (n h : ℕ) (G : Graph h) (C : Cycle h) (i : Fin (logSquaredRounds n))
    (valid : IsCycle C) (contains : Contains G C) :
    Tracks (SampledHonest.realRound A V P n h G C d i)
      (SampledHonest.realRound (programs A) (observed A V d δ) P n h G C (d*m) i) () := by
  unfold SampledHonest.realRound
  rw [dite_eq_left ⟨valid,contains⟩,dite_eq_left ⟨valid,contains⟩,observed_round]
  exact tracks_round δ _ G C valid contains

theorem tracked_sequence {k : ℕ}
    (I : Fin k → Private d) (J : Fin k → Private (d*m))
    (tracked : ∀ i, Tracks (I i) (J i) ())
    (pos : 0 < k) : Tracks (sequence (List.ofFn I)) (sequence (List.ofFn J)) () := by
  have aux (ls : List (Fin k)) (ne : ls ≠ []) :
      Tracks (sequence (ls.map I)) (sequence (ls.map J)) () := by
    induction ls with
    | nil => exact (ne rfl).elim
    | cons i ls ih =>
      intro r σ
      simp only [List.map_cons,SequentialVerifier.sequence,thenDo_branch]
      obtain ⟨marginal,classical⟩ := tracked i σ
      cases ls with
      | nil =>
        simpa only [List.map_nil,SequentialVerifier.sequence,identity_branch] using
          And.intro marginal classical
      | cons j rest =>
        rw [← marginal]
        exact ih (List.cons_ne_nil _ _) _
  have hn : List.finRange k ≠ [] := by
    intro eq
    have len := congrArg List.length eq
    simp only [List.length_finRange,List.length_nil] at len
    exact (Nat.ne_of_gt pos) len
  rw [List.ofFn_eq_map,List.ofFn_eq_map]
  intro r σ
  exact aux (List.finRange k) hn σ

/-- The honest view uses the bounded sampler in every round. -/
def real (A : NativePrograms) (V : A.Verifier) (P : BitProtocol)
    (n h : ℕ) (G : Graph h) (C : Cycle h) (d : ℕ) : Instrument Unit d :=
  sequence (List.ofFn (SampledHonest.realRound A V P n h G C d))

theorem tracks_repeated (A : NativePrograms) (V : A.Verifier) (d : ℕ) (δ : Update m)
    (P : BitProtocol) (n h : ℕ) (G : Graph h) (C : Cycle h)
    (valid : IsCycle C) (contains : Contains G C) :
    Tracks (real A V P n h G C d)
      (real (programs A) (observed A V d δ) P n h G C (d*m)) () :=
  tracked_sequence _ _ (fun i => observed_real A V d δ P n h G C i valid contains)
    (Nat.zero_lt_one.trans_le (le_max_left _ _))

/-- Supply a blank log without changing the private or reference state. -/
def start (X : TrueInput) (a : Fin m) : TrueInput where
  vertices := X.vertices
  graph := X.graph
  witness := X.witness
  validCycle := X.validCycle
  containsCycle := X.containsCycle
  privateDim := X.privateDim*m
  referenceDim := X.referenceDim
  initial := attach a X.initial
  initial_pos := attach_pos _ X.initial_pos
  initial_trace := (attach_trace _ _).trans X.initial_trace

/-- Raw joint output, before the log is measured on the simulated side.
The simulator is the canonical finite-dimensional rewind. -/
def raw (A : NativePrograms) (V : A.Verifier) (P : BitProtocol) (n : ℕ) (X : TrueInput)
    (δ : Update m) (a : Fin m) : ReceiverViews :=
  let B := programs A
  let V' := observed A V X.privateDim δ
  (SampledHonest.programsWith B B.canonicalDilation).schedule.model.views P V' V' n (start X a)

/-- Complete honest joint state, in product coordinates. -/
def output (A : NativePrograms) (V : A.Verifier) (P : BitProtocol) (n : ℕ) (X : TrueInput)
    (δ : Update m) (a : Fin m) : JointOperator (X.privateDim*m) X.referenceDim :=
  (real (programs A) (observed A V X.privateDim δ) P n X.vertices X.graph X.witness
    (X.privateDim*m)).branch () (attach a X.initial)

theorem raw_real (A : NativePrograms) (V : A.Verifier) (P : BitProtocol) (n : ℕ) (X : TrueInput)
    (δ : Update m) (a : Fin m) :
    (raw A V P n X δ a).state false = jointToOperator (output A V P n X δ a) := rfl

/-- The complete repeated execution gives a classical log, and ignoring
it restores the original joint output exactly for every reference. -/
theorem output_law (A : NativePrograms) (V : A.Verifier) (P : BitProtocol) (n : ℕ)
    (X : TrueInput) (δ : Update m) (a : Fin m) :
    forget (output A V P n X δ a) =
      (real A V P n X.vertices X.graph X.witness X.privateDim).branch () X.initial ∧
    ClassicalLog (output A V P n X δ a) := by
  have h := tracks_repeated A V X.privateDim δ P n X.vertices X.graph X.witness
    X.validCycle X.containsCycle (attach a X.initial)
  rw [forget_attach] at h
  exact h

theorem raw_bound {B : SenderSemantics} (hide : StatisticallyHiding B.execution P)
    (C k : ℕ) : ∃ ε : ℕ → ℝ≥0∞, Negligible ε ∧
      ∀ (A : NativePrograms) (V : A.Verifier) (n : ℕ) (X : TrueInput),
        X.vertices ≤ C * (n+1)^k → ∀ m (δ : Update m) (a : Fin m),
          (raw A V P n X δ a).traceDistance ≤ ε n := by
  obtain ⟨ε,negl,h⟩ := uniform_bound hide C k
  exact ⟨ε,negl,fun A V n X hx _ δ a =>
    h (programs A) _ (observed A V X.privateDim δ) n (start X a) hx⟩

end
end OwfCommit.TranscriptBridge
