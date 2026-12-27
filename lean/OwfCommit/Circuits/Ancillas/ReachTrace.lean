import OwfCommit.Circuits.Interactions.ReachTraceInput
import OwfCommit.Transcripts.Simulation.TerminalReach

/-!
# Applying a local input limit before each observed exchange

The guarded device reserves exactly the old message alphabet. At each
reachable request the guard accepts, so even the monitored instruments
coincide before any output is forgotten. We need a sender bound only
for the current security parameter.
-/
namespace OwfCommit.FreshAncilla.Reach

open ClassicalInteraction GuessCircuitCost MatrixGuess InstrumentComposition
open CircuitModel (NandVerifier)
open CircuitModel.NandVerifier.Reach (request_length reply_length)
open TranscriptBridge (Update watchStep monitor)
open TranscriptBridge.Terminal.Reach (budget)
open AdaptiveVerifierProgram (History request)
open CompactReceiver (ordinary)
open RoundScheduleTraffic (Guard empty)
open HonestImplementationTiming (Protocol)
open TranscriptBuffer
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 2500

open private OwfCommit.TranscriptInstrument.taped OwfCommit.TranscriptInstrument.session
  OwfCommit.TranscriptInstrument.tree from OwfCommit.Quantum.TranscriptInstrument

variable {P : BitProtocol} {u m : ℕ} (A : NandVerifier) (J : Round)
  (E : Protocol P) (guard : Guard P J.n u)
  (le : budget (A.logic.denote.retime J.size) J E u ≤ A.limit J.size)
  (δ : Update m) {Ω : Type} [Fintype Ω]

local notation "R" => A.logic.denote.retime J.size
local notation "S" => A.denote.retime J.size
include guard le

theorem taped (H : History J.h) (saved : Edge.Saved R J P u H) (i : Fin (entries J.h))
    (b : Bool) (s : Bits (P.senderCoins J.n)) (p : ℕ) (t : Transcript)
    (small : Edge.Current R J P u t) (room : t.length + p ≤ P.rounds J.n)
    (I K : Edge.Traces R J p → Instrument Ω (J.d*m))
    (next : ∀ x, Edge.Saved R J P u (Edge.finish R J H i t x) → I x = K x) :
    OwfCommit.TranscriptInstrument.taped P J.n
      (watchStep δ i.val ((R).step J H i)) b s p t I =
    OwfCommit.TranscriptInstrument.taped P J.n
      (watchStep δ i.val ((S).step J H i)) b s p t K := by
  induction p generalizing t with
  | zero =>
    apply next
    simpa only [Edge.finish,ordinary,List.append_nil] using saved.update i small none (by simp)
  | succ p ih =>
    let msg := P.send J.n b s t
    have hw : msg.length ≤ u := guard b s t small.length
    rw [OwfCommit.TranscriptInstrument.taped,OwfCommit.TranscriptInstrument.taped]
    apply congrArg₂ thenBranch
    · have fit := A.fit_reply (request J H (.reply i.val t msg))
        ((request_length (J := J) saved
          (reply_length (J := J) i small hw (Trial.limit R J E u))).trans le)
      exact congrArg (monitor (d := J.d) (fun a : Option (Edge.Responses R J) => δ (.exchange i.val msg (a.map Subtype.val)))) fit
    · funext answer
      cases answer with
      | none =>
        apply next
        simpa only [Edge.finish,ordinary,List.append_nil] using
          saved.update i small (some msg) (fun x e => (Option.some.inj e) ▸ hw)
      | some a =>
        dsimp only
        apply ih
        · exact Edge.snoc R J t small (by omega) msg hw a
        · simp only [List.length_append,List.length_cons,List.length_nil]
          omega
        · intro x ok
          apply next
          simpa only [Edge.finish,ordinary,List.append_assoc,List.cons_append,List.nil_append] using ok

private theorem session (H : History J.h) (saved : Edge.Saved R J P u H)
    (i : Fin (entries J.h)) (b : Bool) (s : Option (Bits (P.senderCoins J.n)))
    (I K : Edge.Traces R J (P.rounds J.n) → Instrument Ω (J.d*m))
    (next : ∀ x, Edge.Saved R J P u (Edge.finish R J H i [] x) → I x = K x) :
    OwfCommit.TranscriptInstrument.session P J.n
      (watchStep δ i.val ((R).step J H i)) b s I =
    OwfCommit.TranscriptInstrument.session P J.n
      (watchStep δ i.val ((S).step J H i)) b s K := by
  have fixed (v : Bits (P.senderCoins J.n)) :=
    taped A J E guard le δ H saved i b v _ [] empty (by simp) I K next
  cases s with
  | some v => exact fixed v
  | none => exact congrArg (mix _) (funext fixed)

theorem tree (s : Fin (entries J.h) → Option (Bits (P.senderCoins J.n)))
    (b : Fin (entries J.h) → Bool) (ls : List (Fin (entries J.h)))
    (H : Edge.HistoryFlag J) (saved : Edge.Saved R J P u H.1)
    (I K : Edge.HistoryFlag J → Instrument Ω (J.d*m))
    (finish : ∀ t, Edge.Saved R J P u t.1 → I t = K t) :
    OwfCommit.TranscriptInstrument.tree (P := P) (n := J.n)
      (fun i t => watchStep δ i.val ((R).step J t.1 i)) (Edge.advance R J P) s b ls H I =
    OwfCommit.TranscriptInstrument.tree (P := P) (n := J.n)
      (fun i t => watchStep δ i.val ((S).step J t.1 i)) (Edge.advance R J P) s b ls H K := by
  induction ls generalizing H with
  | nil => exact finish _ saved
  | cons i ls ih =>
    rw [OwfCommit.TranscriptInstrument.tree,OwfCommit.TranscriptInstrument.tree]
    apply session A J E guard le δ H.1 saved i
    intro x ok
    dsimp only
    split
    · exact finish _ ok
    · exact ih _ ok

end
end OwfCommit.FreshAncilla.Reach
