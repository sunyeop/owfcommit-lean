import OwfCommit.Transcripts.Simulation.TerminalRound
import OwfCommit.Transcripts.Encoding.Capacity

/-!
# Repetition and source-level equality of the terminal logger

The updated log value is carried into the next sampled round. The proof
uses the unnormalized path operators of the early monitor to propagate
the equalities through the common classical register. No positivity or
normalization assumption on the input operator is required.
-/
namespace OwfCommit.TranscriptBridge.Terminal
open ClassicalInteraction GuessCircuitCost HamiltonianProtocol
open VerifiedSimulation SequentialVerifier SequentialSoundness
open ArgumentReduction RelationExecution
open TranscriptBuffer (Presentation)
noncomputable section
set_option maxHeartbeats 520000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.TranscriptBridge.Paths.roundPaths from OwfCommit.Transcripts.Simulation.Expansion

variable {m d : ℕ} (δ : Update m)

/-- Congruence for classical log inputs. It is enough that the first
early experiment has a common expansion in classical event paths. -/
theorem sequence_eq {α : Type} (I : α → Family Unit d) (K : α → Instrument Unit (d*m))
    (paths : ∀ i, Paths (I i) ()) (one : ∀ i a, Agrees (I i m δ) (K i) () a a)
    (order : List α) (a : Fin m) :
    Agrees (sequence (order.map fun i => I i m δ)) (sequence (order.map K)) () a a := by
  induction order generalizing a with
  | nil => intro r ρ; rfl
  | cons i rest ih =>
    intro r ρ
    simp only [List.map_cons,SequentialVerifier.sequence,thenDo_branch]
    rw [← one i a r ρ,(paths i).law,InstrumentComposition.branch_sum,
      InstrumentComposition.branch_sum]
    exact Finset.sum_congr rfl fun j _ => ih _ r _

variable {A : NativePrograms} {V : A.Verifier} (S : Presentation A V)
  (P : BitProtocol) (w : Write m) (n h : ℕ) (G : Graph h)
  (C : Cycle h) (d : ℕ) (valid : IsCycle C) (inside : Contains G C)

def play (i : Fin (logSquaredRounds n)) : Instrument Unit (d*m) :=
  let J : Round := ⟨n,h,G,d,i⟩
  ((delayed (S.atRound J) J P w).replies G).sampledHonestInstrument G C valid inside

def run : Instrument Unit (d*m) :=
  sequence (List.ofFn (play S P w n h G C d valid inside))

theorem one_round (i : Fin (logSquaredRounds n)) (a : Fin m) (good : Handles δ w) :
    Agrees (SampledHonest.realRound (programs A) (observed A V d δ) P n h G C (d*m) i)
      (play S P w n h G C d valid inside i) () a a := by
  let J : Round := ⟨n,h,G,d,i⟩
  unfold SampledHonest.realRound
  rw [dite_eq_left ⟨valid,inside⟩,observed_round]
  have eq : A.round V P n h G d i = (S.atRound J).wire P J := S.wire P J
  rw [eq]
  exact sampled δ w good (S.atRound J) J P a C valid inside

theorem repeated (a : Fin m) (good : Handles δ w) :
    Agrees (real (programs A) (observed A V d δ) P n h G C (d*m))
      (run S P w n h G C d valid inside) () a a := by
  simp only [real,run,List.ofFn_eq_map]
  exact sequence_eq δ
    (fun i k f => SampledHonest.realRound (programs A) (observed A V d f) P n h G C (d*k) i)
    (play S P w n h G C d valid inside)
    (OwfCommit.TranscriptBridge.Paths.roundPaths A V P n h G C d valid inside)
    (fun i b => one_round δ S P w n h G C d valid inside i b good)
    (List.finRange _) a

variable {K R} (D : WitnessPreservingReduction K R) (X : TrueSample R) (a : Fin m)

/-- Joint output after all terminal writes and removal of the temporary
statement register. The input log starts at the classical value `a`. -/
def state : JointOperator (X.privateDim*m) X.referenceDim :=
  let Y := lifted D A V n X
  let J := run S P w n Y.vertices Y.graph Y.witness Y.privateDim Y.validCycle Y.containsCycle
  returned (d := X.privateDim) (w := StatementRegister.width X.statement)
    (J.branch () (attach a Y.initial))

theorem source (good : Handles δ w) :
    sourceReal D A V P n X δ a = state S P w n D X a := by
  let Y := lifted D A V n X
  have e := repeated δ S P w n Y.vertices Y.graph Y.witness Y.privateDim
    Y.validCycle Y.containsCycle a good Y.referenceDim Y.initial
  unfold sourceReal output
  rw [e]
  rfl

/-- With an unrestricted terminal update, recording once per round is exact
for every finite statistic. The equality is independent of packet sizes
and of the cost of computing that statistic. -/
theorem source_exact : sourceReal D A V P n X δ a =
    state S P (applyPacket δ) n D X a :=
  source δ S P _ n D X a (handles δ)

end
end OwfCommit.TranscriptBridge.Terminal
