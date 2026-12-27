import OwfCommit.Transcripts.Simulation.TerminalRound
import OwfCommit.Transcripts.Encoding.Capacity

/-!
# Congruence for delayed writes on reachable traffic

The two terminal actions may differ on arbitrarily large inputs. All
continuations are compared on histories satisfying the proved sender
and receiver bounds. Every measured reply is covered, including abort.
-/
namespace OwfCommit.TranscriptBridge.Terminal.Reach
open ClassicalInteraction MatrixGuess InstrumentComposition MatrixSessionHybrid
open HamiltonianProtocol VerifiedSimulation
open AdaptiveVerifierProgram (History request)
open AdaptiveVerifierTree (cycleMessage fullMessage)
open CompactReceiver (ordinary)
open CircuitModel (Interface)
open GuessCircuitCost (Round)
open TranscriptBuffer
open RoundScheduleTraffic (Guard empty)
open HonestImplementationTiming (Protocol)
open CircuitModel.NandVerifier.Reach (phaseLimit request_length common delivery_length
  cycle_length full_length)
open VerifierQuerySize (traceLimit)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 740000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.TranscriptInstrument.taped OwfCommit.TranscriptInstrument.session
  OwfCommit.TranscriptInstrument.tree from OwfCommit.Quantum.TranscriptInstrument
open private OwfCommit.VerifiedSimulation.Replies.measuredReply
  OwfCommit.VerifiedSimulation.Replies.measuredTrial
  OwfCommit.VerifiedSimulation.Replies.measuredFull
  OwfCommit.VerifiedSimulation.Replies.measuredCycle
  OwfCommit.VerifiedSimulation.Replies.permutationBranches from OwfCommit.Simulation.VerifiedSimulation
open private OwfCommit.CompactVerifier.collect_congr from OwfCommit.Protocol.Traffic.CompactVerifier

variable {Ω : Type} [Fintype Ω] {m : ℕ}
  (A : Interface) (J : Round) {P : BitProtocol} {U : ℕ}

section
variable (guard : Guard P J.n U)
include guard

theorem taped_eq (H : History J.h) (saved : Edge.Saved A J P U H) (i : Fin (entries J.h))
    (b : Bool) (s : Bits (P.senderCoins J.n)) (k : ℕ) (t : Transcript)
    (small : Edge.Current A J P U t) (room : t.length + k ≤ P.rounds J.n)
    (L K : Edge.Traces A J k → Instrument Ω (J.d*m))
    (after : ∀ x, Edge.Saved A J P U (Edge.finish A J H i t x) → L x = K x) :
    OwfCommit.TranscriptInstrument.taped P J.n
      (watchStep (silent m) i.val (A.step J H i)) b s k t L =
    OwfCommit.TranscriptInstrument.taped P J.n
      (watchStep (silent m) i.val (A.step J H i)) b s k t K := by
  induction k generalizing t with
  | zero =>
    apply after
    simpa only [Edge.finish,ordinary,List.append_nil] using saved.update i small none (by simp)
  | succ k ih =>
    let w := P.send J.n b s t
    have hw : w.length ≤ U := guard b s t small.length
    rw [OwfCommit.TranscriptInstrument.taped,OwfCommit.TranscriptInstrument.taped]
    apply congrArg (thenBranch _)
    funext o
    cases o with
    | none =>
      apply after
      simpa only [Edge.finish,ordinary,List.append_nil] using
        saved.update i small (some w) (fun v hv => (Option.some.inj hv) ▸ hw)
    | some x =>
      dsimp only
      apply ih
      · exact Edge.snoc A J t small (by omega) w hw x
      · simp only [List.length_append,List.length_cons,List.length_nil]
        omega
      · intro v ok
        apply after
        simpa only [Edge.finish,ordinary,List.append_assoc,List.cons_append,List.nil_append] using ok

theorem session_eq (H : History J.h) (saved : Edge.Saved A J P U H) (i : Fin (entries J.h))
    (b : Bool) (s : Option (Bits (P.senderCoins J.n)))
    (L K : Edge.Traces A J (P.rounds J.n) → Instrument Ω (J.d*m))
    (after : ∀ x, Edge.Saved A J P U (Edge.finish A J H i [] x) → L x = K x) :
    OwfCommit.TranscriptInstrument.session P J.n
      (watchStep (silent m) i.val (A.step J H i)) b s L =
    OwfCommit.TranscriptInstrument.session P J.n
      (watchStep (silent m) i.val (A.step J H i)) b s K := by
  have fixed (a : Bits (P.senderCoins J.n)) :=
    taped_eq A J guard H saved i b a _ [] empty (by simp) L K after
  cases s with
  | some a => exact fixed a
  | none => exact congrArg (mix _) (funext fixed)

theorem tree_eq (s : Fin (entries J.h) → Option (Bits (P.senderCoins J.n)))
    (b : Fin (entries J.h) → Bool) (ls : List (Fin (entries J.h)))
    (H : Edge.HistoryFlag J) (saved : Edge.Saved A J P U H.1)
    (L K : Edge.HistoryFlag J → Instrument Ω (J.d*m))
    (finish : ∀ t, Edge.Saved A J P U t.1 → L t = K t) :
    OwfCommit.TranscriptInstrument.tree (P := P) (n := J.n)
      (fun i t => watchStep (silent m) i.val (A.step J t.1 i))
      (Edge.advance A J P) s b ls H L =
    OwfCommit.TranscriptInstrument.tree (P := P) (n := J.n)
      (fun i t => watchStep (silent m) i.val (A.step J t.1 i))
      (Edge.advance A J P) s b ls H K := by
  induction ls generalizing H with
  | nil => exact finish H saved
  | cons i ls ih =>
    rw [OwfCommit.TranscriptInstrument.tree,OwfCommit.TranscriptInstrument.tree]
    apply session_eq A J guard H.1 saved i
    intro x ok
    dsimp only
    split
    · exact finish _ ok
    · exact ih _ ok

end

def budget (E : Protocol P) (U : ℕ) :=
  let t := traceLimit U (A.cap J.n) (P.rounds J.n)
  phaseLimit J U t (Trial.limit A J E U) + common J U t

variable (E : Protocol P) {u w : Write m} (L : ℕ) (U : ℕ)
  (le : budget A J E U ≤ L) (ok : ∀ z : Message, z.length ≤ L → u z = w z)

local notation "W₁" => (delayed A J P u).replies J.graph
local notation "W₂" => (delayed A J P w).replies J.graph

include le ok

theorem close_eq (guess : Option (Relabeling J.h)) (C : Cycle J.h)
    (tapes : CycleTapes P J.n C) (t : Edge.HistoryFlag J) (saved : Edge.Saved A J P U t.1) :
    OwfCommit.VerifiedSimulation.Replies.measuredReply W₁ guess C tapes t =
    OwfCommit.VerifiedSimulation.Replies.measuredReply W₂ guess C tapes t := by
  let ph := phaseLimit J U (traceLimit U (A.cap J.n) (P.rounds J.n)) (Trial.limit A J E U)
  have low : 2 ≤ ph := by unfold ph phaseLimit; omega
  have stop : (W₁).abortView t.1 = (W₂).abortView t.1 := by
    have e := ok (request J t.1 .abort).encode ((request_length (J := J) (p := .abort) saved low).trans le)
    exact congrArg (fun f => monitor (fun _ => f) ((A.wire P J).abortView t.1)) e
  have deliver (y : Message) (bound : y.length ≤ Trial.limit A J E U) :
      (delayed A J P u).deliver t.1 y = (delayed A J P w).deliver t.1 y := by
    have e := ok (request J t.1 (.deliver y)).encode
      ((request_length (J := J) (p := .deliver y) saved (delivery_length bound J _ _)).trans le)
    exact congrArg (fun f => monitor (fun _ => f) ((A.wire P J).deliver t.1 y)) e
  have full (π : Relabeling J.h) : (W₁).full π C tapes t.1 = (W₂).full π C tapes t.1 :=
    deliver (fullMessage P J π C tapes t.1) (full_length E (J := J) saved π C tapes)
  have cycle : (W₁).cycle C tapes t.1 = (W₂).cycle C tapes t.1 :=
    deliver (cycleMessage P J C tapes t.1) (cycle_length E (J := J) saved C tapes)
  simp only [OwfCommit.VerifiedSimulation.Replies.measuredReply,stop,full,cycle]
  rfl

variable (guard : Guard P J.n U)
include guard

theorem trial_eq (guess : Option (Relabeling J.h)) (C : Cycle J.h)
    (tapes : CycleTapes P J.n C) (G : Graph J.h) :
    OwfCommit.VerifiedSimulation.Replies.measuredTrial W₁ guess C tapes G =
    OwfCommit.VerifiedSimulation.Replies.measuredTrial W₂ guess C tapes G := by
  have saved : Edge.Saved A J P U (History.start J.h) :=
    ⟨fun _ => empty,by simp [History.start]⟩
  unfold OwfCommit.VerifiedSimulation.Replies.measuredTrial TranscriptInstrument.compile
  exact tree_eq A J guard _ _ _ (History.start J.h,false) saved
    _ _ (close_eq A J E L U le ok guess C tapes)

private theorem perm_eq (C : Cycle J.h) (π : Relabeling J.h) (b : Bool) :
    OwfCommit.VerifiedSimulation.Replies.permutationBranches W₁ J.graph C π b =
    OwfCommit.VerifiedSimulation.Replies.permutationBranches W₂ J.graph C π b := by
  cases b <;> simp only [OwfCommit.VerifiedSimulation.Replies.permutationBranches,
    Bool.false_eq_true,ite_false,ite_true,OwfCommit.VerifiedSimulation.Replies.measuredFull,
    OwfCommit.VerifiedSimulation.Replies.measuredCycle,trial_eq A J E L U le ok guard]

theorem sampled_eq (C : Cycle J.h) (valid : IsCycle C) (inside : Contains J.graph C) :
    (W₁).sampledHonestInstrument J.graph C valid inside =
    (W₂).sampledHonestInstrument J.graph C valid inside := by
  unfold Replies.sampledHonestInstrument
  apply congrArg (mix (PermutationDecoder.fromBits J.h J.n))
  funext π
  unfold Replies.honestAtPermutation
  exact OwfCommit.CompactVerifier.collect_congr _ _
    (funext (perm_eq A J E L U le ok guard C π)) _ _

end
end OwfCommit.TranscriptBridge.Terminal.Reach
