import OwfCommit.Transcripts.Simulation.Memory
import OwfCommit.Simulation.SampledHonest

/-!
# Observing a verifier's classical messages

A separate register is updated at each wire operation. The verifier sees
its usual private state and public history and cannot consult the log.
Forgetting the register recovers the verifier's marginal on each branch,
including the branch weight.
-/
namespace OwfCommit.TranscriptBridge
open ClassicalInteraction InstrumentComposition Matrix MatrixSessionHybrid
open HamiltonianProtocol MatrixGuess VerifiedSimulation

noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false

/-- An exchange records its edge and incoming packet even when the verifier
aborts. For a missing or malformed challenge the observer records `none`.
Delivery records the encoded response. No private measurement outcome is
added unless it appears on the wire. -/
inductive Event where
  | exchange (edge : ℕ) (incoming : Message) (reply : Option Message)
  | challenge (bit : Option Bool)
  | deliver (response : Message)
  | abort
  deriving DecidableEq

/-- The log can be a bounded string buffer or a smaller statistic. -/
abbrev Update (m : ℕ) := Event → Fin m → Fin m

variable {P : BitProtocol} {n h d m r : ℕ}

def watchStep (δ : Update m) (i : ℕ) (S : Step d) : Step (d*m) where
  messages := S.messages
  instrument t w := monitor (fun b => δ (.exchange i w (b.map Subtype.val))) (S.instrument t w)

/-- Add logging to each actual wire operation, independently of whether
the original verifier keeps or erases any classical messages. -/
def watch (δ : Update m) (W : WireLogic P n h d) : WireLogic P n h (d*m) where
  pre := {
    History := W.pre.History
    start := W.pre.start
    step := fun i t => watchStep δ i.val (W.pre.step i t)
    advance := W.pre.advance
    challenge := fun t => monitor (fun b => δ (.challenge b)) (W.pre.challenge t) }
  commitments := W.commitments
  deliver t w := monitor (fun _ => δ (.deliver w)) (W.deliver t w)
  abortView t := monitor (fun _ => δ .abort) (W.abortView t)

theorem exchange (δ : Update m) (W : WireLogic P n h d) (i : Fin (entries h))
    (t : W.pre.History) (s : Transcript) (w : Message)
    (b : Option (↥(W.pre.step i t).messages)) (a : Fin m) (ρ : JointOperator d r) :
    (((watch δ W).pre.step i t).instrument s w).branch b (attach a ρ) =
      attach (δ (.exchange i.val w (b.map Subtype.val)) a)
        (((W.pre.step i t).instrument s w).branch b ρ) := monitor_attach ..

theorem challenge (δ : Update m) (W : WireLogic P n h d) (t : W.pre.History)
    (b : Option Bool) (a : Fin m) (ρ : JointOperator d r) :
    ((watch δ W).pre.challenge t).branch b (attach a ρ) =
      attach (δ (.challenge b) a) ((W.pre.challenge t).branch b ρ) := monitor_attach ..

theorem deliver (δ : Update m) (W : WireLogic P n h d) (t : W.pre.History)
    (w : Message) (a : Fin m) (ρ : JointOperator d r) :
    ((watch δ W).deliver t w).branch () (attach a ρ) =
      attach (δ (.deliver w) a) ((W.deliver t w).branch () ρ) := monitor_attach ..

theorem abort (δ : Update m) (W : WireLogic P n h d) (t : W.pre.History)
    (a : Fin m) (ρ : JointOperator d r) :
    ((watch δ W).abortView t).branch () (attach a ρ) =
      attach (δ .abort a) ((W.abortView t).branch () ρ) := monitor_attach ..

variable {Ω Ξ : Type} [Fintype Ω] [Fintype Ξ]

/-- Pointwise comparison on an unnormalized branch, for all reference
dimensions and all joint inputs. -/
def Tracks (I : Instrument Ω d) (J : Instrument Ω (d*m)) (z : Ω) : Prop :=
  ∀ {r : ℕ} (σ : JointOperator (d*m) r),
    forget (J.branch z σ) = I.branch z (forget σ) ∧ ClassicalLog (J.branch z σ)

theorem tracks_monitor (δ : Ω → Fin m → Fin m) (I : Instrument Ω d) (o : Ω) :
    Tracks I (monitor δ I) o := fun σ =>
  ⟨forget_monitor δ I o σ,monitor_classical δ I o σ⟩

private theorem tracks_then {I : Instrument Ω d} {J : Instrument Ω (d*m)}
    {L : Ω → Instrument Ξ d} {K : Ω → Instrument Ξ (d*m)} {z : Ξ}
    (first : ∀ o, Tracks I J o) (next : ∀ o, Tracks (L o) (K o) z) :
    Tracks (thenBranch I L) (thenBranch J K) z := by
  intro r σ
  rw [thenBranch_branch, thenBranch_branch, forget_sum]
  constructor
  · apply Finset.sum_congr rfl
    intro o _
    rw [(next o _).1,(first o σ).1]
  · exact classical_sum _ _ fun o => (next o _).2

private theorem tracks_mix {L : Ω → Instrument Ξ d} {K : Ω → Instrument Ξ (d*m)}
    {z : Ξ} (μ : PMF Ω) (next : ∀ o, Tracks (L o) (K o) z) :
    Tracks (mix μ L) (mix μ K) z := by
  intro r σ
  rw [mix_branch,mix_branch,forget_sum]
  constructor
  · apply Finset.sum_congr rfl
    intro o _
    rw [forget_smul,(next o σ).1]
  · apply classical_sum
    intro o a b ne
    simp only [sector,Matrix.mul_smul,Matrix.smul_mul]
    exact (congrArg ((μ o).toReal • ·) ((next o σ).2 a b ne)).trans (smul_zero _)

private theorem tracks_mark {I : Instrument Unit d} {J : Instrument Unit (d*m)}
    (hIJ : Tracks I J ()) : Tracks (mark true I) (mark true J) true := by
  intro r σ
  simp only [mark_branch,ite_true]
  exact hIJ σ

private theorem tracks_miss (I : Instrument Unit d) (J : Instrument Unit (d*m)) :
    Tracks (mark false I) (mark false J) true := by
  intro r σ
  simp [mark_branch,ClassicalLog,sector]

open private OwfCommit.TranscriptInstrument.taped OwfCommit.TranscriptInstrument.session
  OwfCommit.TranscriptInstrument.tree from OwfCommit.Quantum.TranscriptInstrument

private theorem tracks_taped (δ : Update m) (i : ℕ) (S : Step d)
    (b : Bool) (s : Bits (P.senderCoins n)) (k : ℕ) (t : Transcript)
    (L : PublicTrace (↥S.messages) k → Instrument Ω d)
    (K : PublicTrace (↥S.messages) k → Instrument Ω (d*m)) (z : Ω)
    (next : ∀ u, Tracks (L u) (K u) z) :
    Tracks (OwfCommit.TranscriptInstrument.taped P n S b s k t L)
      (OwfCommit.TranscriptInstrument.taped P n (watchStep δ i S) b s k t K) z := by
  induction k generalizing t with
  | zero => exact next ()
  | succ k ih =>
    rw [OwfCommit.TranscriptInstrument.taped,OwfCommit.TranscriptInstrument.taped]
    apply tracks_then (fun o => tracks_monitor _ _ o)
    intro o
    cases o with
    | none => exact next _
    | some u => exact ih _ _ _ (fun _ => next _)

private theorem tracks_session (δ : Update m) (i : ℕ) (S : Step d)
    (b : Bool) (s : Option (Bits (P.senderCoins n)))
    (L : PublicTrace (↥S.messages) (P.rounds n) → Instrument Ω d)
    (K : PublicTrace (↥S.messages) (P.rounds n) → Instrument Ω (d*m)) (z : Ω)
    (next : ∀ u, Tracks (L u) (K u) z) :
    Tracks (OwfCommit.TranscriptInstrument.session P n S b s L)
      (OwfCommit.TranscriptInstrument.session P n (watchStep δ i S) b s K) z := by
  cases s with
  | some s => exact tracks_taped δ i S b s _ [] L K z next
  | none => exact tracks_mix _ fun s => tracks_taped δ i S b s _ [] L K z next

private theorem tracks_tree {H : Type}
    (δ : Update m) (step : Fin (entries h) → H → Step d)
    (advance : (i : Fin (entries h)) → (t : H) →
      PublicTrace (↥(step i t).messages) (P.rounds n) → H)
    (s : Fin (entries h) → Option (Bits (P.senderCoins n))) (b : Fin (entries h) → Bool)
    (ls : List (Fin (entries h))) (t : H)
    (L : H → Instrument Ω d) (K : H → Instrument Ω (d*m)) (z : Ω)
    (next : ∀ u, Tracks (L u) (K u) z) :
    Tracks (OwfCommit.TranscriptInstrument.tree (P := P) (n := n) step advance s b ls t L)
      (OwfCommit.TranscriptInstrument.tree (P := P) (n := n)
        (fun i t => watchStep δ i.val (step i t)) advance s b ls t K) z := by
  induction ls generalizing t with
  | nil => exact next t
  | cons i ls ih =>
    rw [OwfCommit.TranscriptInstrument.tree,OwfCommit.TranscriptInstrument.tree]
    apply tracks_session (P := P) (n := n) δ i.val (step i t)
    intro u
    dsimp only
    split
    · exact next _
    · exact ih _

open private OwfCommit.VerifiedSimulation.Replies.measuredReply
  OwfCommit.VerifiedSimulation.Replies.measuredTrial OwfCommit.VerifiedSimulation.Replies.measuredFull
  OwfCommit.VerifiedSimulation.Replies.measuredCycle OwfCommit.VerifiedSimulation.Replies.permutationBranches
  OwfCommit.VerifiedSimulation.Replies.fullFamily OwfCommit.VerifiedSimulation.Replies.cycleFamily
  from OwfCommit.Simulation.VerifiedSimulation

private theorem tracks_reply (δ : Update m) (W : WireLogic P n h d) (G : Graph h)
    (guess : Option (Relabeling h)) (C : Cycle h) (tapes : CycleTapes P n C) (t : W.pre.Context) :
    Tracks (OwfCommit.VerifiedSimulation.Replies.measuredReply (W.replies G) guess C tapes t)
      (OwfCommit.VerifiedSimulation.Replies.measuredReply
        ((watch δ W).replies G) guess C tapes t) true := by
  simp only [OwfCommit.VerifiedSimulation.Replies.measuredReply]
  split
  · cases guess with
    | none => exact tracks_miss _ _
    | some π => exact tracks_mark (tracks_monitor (fun _ => δ .abort) _ _)
  · apply tracks_then (fun o => tracks_monitor (fun b => δ (.challenge b)) _ o)
    intro o
    cases guess <;> rcases o with _ | (_ | _)
    · exact tracks_miss _ _
    · exact tracks_miss _ _
    · exact tracks_mark (tracks_monitor _ _ _)
    · exact tracks_mark (tracks_monitor (fun _ => δ .abort) _ _)
    · exact tracks_mark (tracks_monitor _ _ _)
    · exact tracks_miss _ _

private theorem tracks_trial (δ : Update m) (W : WireLogic P n h d) (G : Graph h)
    (guess : Option (Relabeling h)) (C : Cycle h) (tapes : CycleTapes P n C) (g : Graph h) :
    Tracks (OwfCommit.VerifiedSimulation.Replies.measuredTrial (W.replies G) guess C tapes g)
      (OwfCommit.VerifiedSimulation.Replies.measuredTrial
        ((watch δ W).replies G) guess C tapes g) true := by
  let E := W.pre.engine guess.isNone
  let Q := E.plan C tapes
  intro r σ
  exact tracks_tree (P := P) (n := n) (h := h) δ Q.step Q.advance Q.retained
    (fun i => g ((edgeOrder h).get i)) (List.finRange (entries h)) (E.start C tapes)
    _ _ true (tracks_reply δ W G guess C tapes) σ

private theorem tracks_full (δ : Update m) (W : WireLogic P n h d) (G g : Graph h)
    (π : Relabeling h) :
    Tracks (OwfCommit.VerifiedSimulation.Replies.measuredFull (W.replies G) g π)
      (OwfCommit.VerifiedSimulation.Replies.measuredFull ((watch δ W).replies G) g π) true := by
  unfold OwfCommit.VerifiedSimulation.Replies.measuredFull
  exact tracks_mix _ fun _ => tracks_trial δ W G _ _ _ _

private theorem tracks_cycle (δ : Update m) (W : WireLogic P n h d) (G g : Graph h)
    (C : Cycle h) :
    Tracks (OwfCommit.VerifiedSimulation.Replies.measuredCycle (W.replies G) g C)
      (OwfCommit.VerifiedSimulation.Replies.measuredCycle ((watch δ W).replies G) g C) true := by
  unfold OwfCommit.VerifiedSimulation.Replies.measuredCycle
  exact tracks_mix _ fun _ => tracks_trial δ W G _ _ _ _

/-- Forgetting the log on the successful forward branch recovers the
unnormalized state of the unobserved trial, including its match probability. -/
theorem tracks_matched (δ : Update m) (W : WireLogic P n h d) (G : Graph h) :
    Tracks ((W.replies G).samplerInstrument G)
      (((watch δ W).replies G).samplerInstrument G) true := by
  unfold Replies.samplerInstrument
  apply tracks_mix
  intro b
  cases b
  · simp only [Bool.false_eq_true,ite_false,OwfCommit.VerifiedSimulation.Replies.fullFamily]
    exact tracks_mix _ fun _ => tracks_full δ W G _ _
  · simp only [ite_true,OwfCommit.VerifiedSimulation.Replies.cycleFamily]
    exact tracks_mix _ fun _ => tracks_cycle δ W G _ _

/-- At a fixed relabeling, both possible honest responses are included.
This covers early termination and an absent or malformed challenge. -/
theorem tracks_permutation (δ : Update m) (W : WireLogic P n h d) (G : Graph h)
    (C : Cycle h) (valid : IsCycle C) (contains : Contains G C) (π : Relabeling h) :
    Tracks ((W.replies G).honestAtPermutation G C valid contains π)
      (((watch δ W).replies G).honestAtPermutation G C valid contains π) () := by
  have hb (b : Bool) :
      Tracks (OwfCommit.VerifiedSimulation.Replies.permutationBranches (W.replies G) G C π b)
        (OwfCommit.VerifiedSimulation.Replies.permutationBranches
          ((watch δ W).replies G) G C π b) true := by
    cases b
    · exact tracks_full δ W G _ _
    · exact tracks_cycle δ W G _ _
  intro r σ
  rw [Replies.honestAtPermutation, Replies.honestAtPermutation,
    InstrumentCollection.collect_branch,InstrumentCollection.collect_branch,forget_sum]
  exact ⟨Finset.sum_congr rfl fun b _ => (hb b σ).1, classical_sum _ _ fun b => (hb b σ).2⟩

/-- The same conclusion holds for the actual bounded honest permutation
sampler. It uses a single permutation, including on abort. -/
theorem tracks_round (δ : Update m) (W : WireLogic P n h d) (G : Graph h)
    (C : Cycle h) (valid : IsCycle C) (contains : Contains G C) :
    Tracks ((W.replies G).sampledHonestInstrument G C valid contains)
      (((watch δ W).replies G).sampledHonestInstrument G C valid contains) () := by
  unfold Replies.sampledHonestInstrument
  exact tracks_mix _ (tracks_permutation δ W G C valid contains)

end
end OwfCommit.TranscriptBridge
