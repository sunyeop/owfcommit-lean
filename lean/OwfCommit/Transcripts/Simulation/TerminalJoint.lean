import OwfCommit.Transcripts.Simulation.TerminalCapacity
import OwfCommit.Circuits.Participants.RoundCongruence

/-!
# Equality of the monitored channels on all joint inputs

Every contributing branch encounters a monitored operation. Its first
such operation removes coherences between distinct input log values.
The branch therefore depends only on the diagonal log blocks, even if the
input log was entangled with private memory or the reference.
-/
namespace OwfCommit.TranscriptBridge.Terminal.Joint
open ClassicalInteraction MatrixGuess InstrumentComposition MatrixSessionHybrid
open HamiltonianProtocol VerifiedSimulation SequentialSoundness
open AdaptiveVerifierProgram (History request)
open CircuitModel (Interface SameChannel)
open TranscriptBuffer (Presentation)
open GuessCircuitCost (Round)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 640000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.TranscriptInstrument.taped OwfCommit.TranscriptInstrument.session
  OwfCommit.TranscriptInstrument.tree from OwfCommit.Quantum.TranscriptInstrument
open private OwfCommit.VerifiedSimulation.Replies.measuredReply
  OwfCommit.VerifiedSimulation.Replies.measuredTrial
  OwfCommit.VerifiedSimulation.Replies.measuredFull
  OwfCommit.VerifiedSimulation.Replies.measuredCycle
  OwfCommit.VerifiedSimulation.Replies.permutationBranches from OwfCommit.Simulation.VerifiedSimulation

variable {Ω Ξ : Type} [Fintype Ω] [Fintype Ξ] {m d r n : ℕ}

/-- The branch depends on the input only through the private and reference
operators in the diagonal blocks of the log register. -/
def Diagonal (I : Instrument Ω (d*m)) (z : Ω) : Prop :=
  ∀ {r : ℕ} (σ τ : JointOperator (d*m) r),
    (∀ a : Fin m, sector a a σ = sector a a τ) → I.branch z σ = I.branch z τ

/-- For branches with this property, equality on every fixed classical log
value extends by linearity to equality on arbitrary joint inputs. -/
theorem extend {I K : Instrument Unit (d*m)} (A : Diagonal I ()) (B : Diagonal K ())
    (eq : ∀ a, Agrees I K () a a) : SameChannel I K := by
  intro r σ
  let τ := ∑ a : Fin m, attach a (sector a a σ)
  have diag (a : Fin m) : sector a a σ = sector a a τ := by
    unfold τ
    rw [sector_sum,Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
    · simp [sector_attach]
    · intro b _ ne
      simp [sector_attach,Ne.symm ne]
  rw [A σ τ diag,B σ τ diag]
  unfold τ
  rw [branch_sum,branch_sum]
  exact Finset.sum_congr rfl fun a _ => eq a r _

private theorem first {f : Ω → Fin m → Fin m} {I : Instrument Ω d}
    {K : Ω → Instrument Ξ (d*m)} {z : Ξ} :
    Diagonal (thenBranch (monitor f I) K) z := by
  intro r σ τ eq
  rw [thenBranch_branch,thenBranch_branch]
  apply Finset.sum_congr rfl
  intro o _
  simp_rw [monitor_branch,eq]

private theorem mixed (μ : PMF Ω) {K : Ω → Instrument Ξ (d*m)} {z : Ξ}
    (h : ∀ x, Diagonal (K x) z) : Diagonal (mix μ K) z := by
  intro r σ τ eq
  rw [mix_branch,mix_branch]
  apply Finset.sum_congr rfl
  intro o _
  rw [h o σ τ eq]

variable (δ : Update m) {P : BitProtocol}

private theorem session (i : ℕ) (S : Step d) (b : Bool) (s : Option (Bits (P.senderCoins n)))
    (K : PublicTrace (↥S.messages) (P.rounds n) → Instrument Ω (d*m)) (z : Ω)
    (last : ∀ x, Diagonal (K x) z) :
    Diagonal (OwfCommit.TranscriptInstrument.session P n (watchStep δ i S) b s K) z := by
  have fixed (a : Bits (P.senderCoins n)) (k : ℕ)
      (L : PublicTrace (↥S.messages) k → Instrument Ω (d*m))
      (ok : ∀ x, Diagonal (L x) z) :
      Diagonal (OwfCommit.TranscriptInstrument.taped P n (watchStep δ i S) b a k [] L) z := by
    cases k with
    | zero => exact ok ()
    | succ k =>
      rw [OwfCommit.TranscriptInstrument.taped]
      exact first
  intro r σ τ eq
  cases s with
  | some a => exact fixed a _ K last σ τ eq
  | none => exact mixed (PMF.uniformOfFintype _) (fun a => fixed a _ K last) σ τ eq

variable (A : Interface) (J : Round)

private theorem tree (s : Fin (entries J.h) → Option (Bits (P.senderCoins J.n)))
    (b : Fin (entries J.h) → Bool) (ls : List (Fin (entries J.h)))
    (H : TranscriptBuffer.Edge.HistoryFlag J)
    (K : TranscriptBuffer.Edge.HistoryFlag J → Instrument Ω (J.d*m)) (z : Ω)
    (last : ∀ t, Diagonal (K t) z) :
    Diagonal (OwfCommit.TranscriptInstrument.tree (P := P) (n := J.n)
      (fun i t => watchStep δ i.val (A.step J t.1 i))
      (TranscriptBuffer.Edge.advance A J P) s b ls H K) z := by
  induction ls generalizing H with
  | nil => exact last H
  | cons i ls ih =>
    rw [OwfCommit.TranscriptInstrument.tree]
    apply session (P := P) (n := J.n) δ i.val (A.step J H.1 i)
    intro x
    split
    · exact last _
    · exact ih _

variable (P : BitProtocol) (f : History J.h → Message → Fin m → Fin m)
  (g : History J.h → Fin m → Fin m)

private def wire : WireLogic P J.n J.h (J.d*m) where
  pre := (watch δ (A.wire P J)).pre
  commitments := History.commitments
  deliver H y := monitor (fun _ => f H y) ((A.wire P J).deliver H y)
  abortView H := monitor (fun _ => g H) ((A.wire P J).abortView H)

local notation "W₀" => (wire δ A J P f g).replies J.graph

private theorem close (guess : Option (Relabeling J.h)) (C : Cycle J.h)
    (tapes : CycleTapes P J.n C) (t : TranscriptBuffer.Edge.HistoryFlag J) :
    Diagonal (OwfCommit.VerifiedSimulation.Replies.measuredReply W₀ guess C tapes t) true := by
  simp only [OwfCommit.VerifiedSimulation.Replies.measuredReply]
  split
  · have abort : Diagonal ((W₀).abortView t.1) () := by
      intro r σ τ eq
      change (monitor (fun _ => g t.1) ((A.wire P J).abortView t.1)).branch () σ = _
      change _ = (monitor (fun _ => g t.1) ((A.wire P J).abortView t.1)).branch () τ
      simp_rw [monitor_branch,eq]
    intro r σ τ eq
    cases guess <;> simp [mark_branch,abort σ τ eq]
  · exact first

private theorem trial (guess : Option (Relabeling J.h)) (C : Cycle J.h)
    (tapes : CycleTapes P J.n C) (G : Graph J.h) :
    Diagonal (OwfCommit.VerifiedSimulation.Replies.measuredTrial W₀ guess C tapes G) true := by
  unfold OwfCommit.VerifiedSimulation.Replies.measuredTrial TranscriptInstrument.compile
  exact tree (P := P) δ A J _ _ _ _ _ _ (close δ A J P f g guess C tapes)

private theorem part (C : Cycle J.h) (π : Relabeling J.h) (b : Bool) :
    Diagonal (OwfCommit.VerifiedSimulation.Replies.permutationBranches W₀ J.graph C π b) true := by
  cases b <;> simp only [OwfCommit.VerifiedSimulation.Replies.permutationBranches,
    Bool.false_eq_true,ite_false,ite_true,OwfCommit.VerifiedSimulation.Replies.measuredFull,
    OwfCommit.VerifiedSimulation.Replies.measuredCycle]
  · exact mixed _ fun _ => trial δ A J P f g _ _ _ _
  · exact mixed _ fun _ => trial δ A J P f g _ _ _ _

private theorem diagonal (C : Cycle J.h) (valid : IsCycle C) (inside : Contains J.graph C) :
    Diagonal ((W₀).sampledHonestInstrument J.graph C valid inside) () := by
  apply mixed
  intro π r σ τ eq
  simp only [Replies.honestAtPermutation,InstrumentCollection.collect_branch]
  exact Finset.sum_congr rfl fun b _ => part δ A J P f g C π b σ τ eq

theorem sampled (w : Write m) (good : Handles δ w)
    (C : Cycle J.h) (valid : IsCycle C) (inside : Contains J.graph C) :
    SameChannel (((watch δ (A.wire P J)).replies J.graph).sampledHonestInstrument
      J.graph C valid inside) (((delayed A J P w).replies J.graph).sampledHonestInstrument
      J.graph C valid inside) := by
  refine extend ?_ ?_ fun a => Terminal.sampled δ w good A J P a C valid inside
  · exact diagonal δ A J P (fun _ y => δ (.deliver y)) (fun _ => δ .abort) C valid inside
  · exact diagonal (silent m) A J P (fun H y => w (request J H (.deliver y)).encode)
      (fun H => w (request J H .abort).encode) C valid inside

theorem repeated {N : NativePrograms} {V : N.Verifier} (S : Presentation N V)
    (w : Write m) (good : Handles δ w)
    (n h : ℕ) (G : Graph h) (C : Cycle h) (d : ℕ) (valid : IsCycle C) (inside : Contains G C) :
    SameChannel (real (programs N) (observed N V d δ) P n h G C (d*m))
      (run S P w n h G C d valid inside) := by
  apply SameChannel.sequence
  intro i
  let J : Round := ⟨n,h,G,d,i⟩
  unfold SampledHonest.realRound
  rw [dite_eq_left ⟨valid,inside⟩,observed_round]
  have eq : N.round V P n h G d i = (S.atRound J).wire P J := S.wire P J
  rw [eq]
  intro r ρ
  exact sampled δ (S.atRound J) J P w good C valid inside ρ

/-- The same statement on the fixed public circuit width. -/
theorem fixed {N : NativePrograms} {V : N.Verifier} (S : Presentation N V)
    (E : HonestImplementationTiming.Protocol P) (W : Writer)
    (n h : ℕ) (G : Graph h) (C : Cycle h) (d : ℕ) (valid : IsCycle C) (inside : Contains G C)
    (B : ℕ) {U : ℕ → ℕ} (guard : RoundScheduleTraffic.Guard P n (U n))
    (fit : ∀ i, packetLimit S E U ⟨n,h,G,d,i⟩ ≤ B) :
    SameChannel (real (programs N) (observed N V d (TranscriptBuffer.update B))
      P n h G C (d * 2^(B+2)))
      (run S P (W.step B B) n h G C d valid inside) := by
  let u := writeBlock W.transform B
  have ok : ∀ z : Message, z.length ≤ B → u z = W.step B B z :=
    fun _ bound => funext fun b => (W.step_eq bound B b).symm
  have each (i : Fin (logSquaredRounds n)) :
      play S P u n h G C d valid inside i =
        play S P (W.step B B) n h G C d valid inside i := by
    let J : Round := ⟨n,h,G,d,i⟩
    exact Reach.sampled_eq (S.atRound J) J E B (U n) (fit i) ok guard C valid inside
  unfold run
  rw [← funext each]
  intro r ρ
  exact repeated _ P S u (handles_write W.accurate B) n h G C d valid inside ρ

end
end OwfCommit.TranscriptBridge.Terminal.Joint
