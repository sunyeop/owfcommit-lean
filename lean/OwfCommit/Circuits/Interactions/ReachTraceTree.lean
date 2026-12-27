import OwfCommit.Circuits.Interactions.ReachTraceInput

/-!
# Reachability through adaptive edges

For a partially played edge, combine the prefix already sent with the
remaining trace. A successful reply spends one round of the remaining
budget. An abort saves the last incoming packet separately. In both
cases the resulting history satisfies the full table invariant.
-/
namespace OwfCommit.CircuitModel.NandVerifier

open ClassicalInteraction GuessCircuitCost InstrumentComposition MatrixGuess
open AdaptiveVerifierProgram (History request)
open CompactReceiver (ordinary)
open RoundScheduleTraffic (empty)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 2600

open private OwfCommit.TranscriptInstrument.taped OwfCommit.TranscriptInstrument.session
  OwfCommit.TranscriptInstrument.tree from OwfCommit.Quantum.TranscriptInstrument

abbrev Recorded (J : Round) := History J.h × Bool

def completeEdge (A : NandVerifier) (J : Round) (H : History J.h)
    (edge : Fin (entries J.h)) (current : Transcript) {k : ℕ} (x : A.Observations J k) :
    History J.h :=
  H.advance edge (current ++ (ordinary k x).1,(ordinary k x).2)

def advance (A : NandVerifier) (P : BitProtocol) (J : Round) (edge : Fin (entries J.h))
    (hist : Recorded J) (x : A.Observations J (P.rounds J.n)) : Recorded J :=
  (A.completeEdge J hist.1 edge [] x,hist.2 || MatrixSessionHybrid.PublicTrace.aborted x)

namespace Covers

variable {A : NandVerifier} {P : BitProtocol} {U : ℕ → ℕ}
  (H : A.Covers P U) {Ω : Type} [Fintype Ω] (J : Round)
include H

local notation "rawStep" => (A.logic.denote.retime J.size).step J
local notation "boundedStep" => (A.denote.retime J.size).step J

theorem taped_eq (hist : History J.h) (saved : A.Saved P U J hist)
    (edge : Fin (entries J.h)) (bit : Bool) (tape : Bits (P.senderCoins J.n))
    (k : ℕ) (current : Transcript) (small : A.Partial P U J current)
    (room : current.length + k ≤ P.rounds J.n)
    (I K : A.Observations J k → Instrument Ω J.d)
    (next : ∀ x, A.Saved P U J (A.completeEdge J hist edge current x) → I x = K x) :
    OwfCommit.TranscriptInstrument.taped P J.n (rawStep hist edge) bit tape k current I =
    OwfCommit.TranscriptInstrument.taped P J.n (boundedStep hist edge) bit tape k current K := by
  induction k generalizing current with
  | zero =>
    apply next
    simpa only [completeEdge,ordinary,List.append_nil] using
      saved.update edge small none (by simp)
  | succ k ih =>
    let w := P.send J.n bit tape current
    have width : w.length ≤ U J.n := H.guard J.n bit tape current small.length
    rw [OwfCommit.TranscriptInstrument.taped,OwfCommit.TranscriptInstrument.taped]
    apply congrArg₂ thenBranch
    · exact A.fit_reply (request J hist (.reply edge.val current w))
        (H.reply J hist saved edge current small bit tape)
    · funext answer
      cases answer with
      | none =>
        apply next
        simpa only [completeEdge,ordinary,List.append_nil] using
          saved.update edge small (some w) (fun m hm => (Option.some.inj hm) ▸ width)
      | some a =>
        dsimp only
        apply ih
        · exact partial_snoc small (by omega) width a
        · simp only [List.length_append,List.length_cons,List.length_nil]
          omega
        · intro x valid
          apply next
          simpa only [completeEdge,ordinary,List.append_assoc,List.cons_append,List.nil_append]
            using valid

theorem session_eq (hist : History J.h) (saved : A.Saved P U J hist)
    (edge : Fin (entries J.h)) (bit : Bool) (tape : Option (Bits (P.senderCoins J.n)))
    (I K : A.Observations J (P.rounds J.n) → Instrument Ω J.d)
    (next : ∀ x, A.Saved P U J (A.completeEdge J hist edge [] x) → I x = K x) :
    OwfCommit.TranscriptInstrument.session P J.n (rawStep hist edge) bit tape I =
    OwfCommit.TranscriptInstrument.session P J.n (boundedStep hist edge) bit tape K := by
  have fixed (s : Bits (P.senderCoins J.n)) :=
    H.taped_eq J hist saved edge bit s _ [] empty (by simp) I K next
  cases tape with
  | some s => exact fixed s
  | none => exact congrArg (mix _) (funext fixed)

theorem tree_eq (bits : Fin (entries J.h) → Bool)
    (retained : Fin (entries J.h) → Option (Bits (P.senderCoins J.n)))
    (edges : List (Fin (entries J.h))) (hist : Recorded J) (saved : A.Saved P U J hist.1)
    (I K : Recorded J → Instrument Ω J.d)
    (finish : ∀ h, A.Saved P U J h.1 → I h = K h) :
    OwfCommit.TranscriptInstrument.tree (P := P) (n := J.n)
      (fun i h => rawStep h.1 i) (A.advance P J) retained bits edges hist I =
    OwfCommit.TranscriptInstrument.tree (P := P) (n := J.n)
      (fun i h => boundedStep h.1 i) (A.advance P J) retained bits edges hist K := by
  induction edges generalizing hist with
  | nil => exact finish hist saved
  | cons edge tail ih =>
    rw [OwfCommit.TranscriptInstrument.tree,OwfCommit.TranscriptInstrument.tree]
    apply H.session_eq J hist.1 saved edge
    intro x valid
    dsimp only
    split
    · exact finish _ valid
    · exact ih _ valid

end Covers
end
end OwfCommit.CircuitModel.NandVerifier
