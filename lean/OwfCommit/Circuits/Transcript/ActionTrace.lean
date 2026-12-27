import OwfCommit.Circuits.Transcript.ActionBind

/-!
# Reachable commitment exchanges with an unchanged record

Use the source alphabet to bound the trace at each step. Every measured
reply that survives the comparison has the same raw message in the
other alphabet. Thus the next request is covered by the original
traffic bound, even if the enlarged device reserves more messages.
-/
namespace OwfCommit.TranscriptCircuit.Records

open ClassicalInteraction MatrixGuess InstrumentComposition MatrixSessionHybrid
open GuessCircuitCost (Round)
open FrontierCircuit (Device)
open CircuitAlphabet (SameTrace)
open AdaptiveVerifierProgram (History request)
open CompactReceiver (ordinary)
open TranscriptBridge (watchStep)
open TranscriptBridge.Terminal (Agrees Write silent mix_eq)
open TranscriptBridge.Terminal.Reach (budget)
open RoundScheduleTraffic (Guard empty)
open HonestImplementationTiming (Protocol)
open CircuitModel.NandVerifier.Reach (request_length reply_length)
open TranscriptBuffer
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 660000
set_option maxRecDepth 3000

open private OwfCommit.TranscriptInstrument.taped OwfCommit.TranscriptInstrument.session
  OwfCommit.TranscriptInstrument.tree from OwfCommit.Quantum.TranscriptInstrument

variable {A B : Device} {J : Round} {k U L : ℕ} {w : Write (2^k)} {P : BitProtocol}
  (H : Records A B J k w L) (E : Protocol P) (guard : Guard P J.n U)
  (le : budget (A.denote.retime J.size) J E U ≤ L)
  {Ω : Type} [Fintype Ω]

local notation "A₀" => A.denote.retime J.size
local notation "J₁" => wider k J
local notation "B₁" => B.denote.retime (J₁).size

include H guard le

theorem taped (hist : History J.h) (saved : Edge.Saved A₀ J P U hist)
    (i : Fin (entries J.h)) (b : Bool) (s : Bits (P.senderCoins J.n))
    (p : ℕ) (t : Transcript) (small : Edge.Current A₀ J P U t)
    (room : t.length + p ≤ P.rounds J.n)
    (I : Edge.Traces A₀ J p → Instrument Ω (J.d * 2^k))
    (K : Edge.Traces B₁ J₁ p → Instrument Ω (J.d * 2^k))
    (z : Ω) (a : Fin (2^k))
    (after : ∀ x y, SameTrace x y → Edge.Saved A₀ J P U (Edge.finish A₀ J hist i t x) →
      Agrees (I x) (K y) z a a) :
    Agrees (OwfCommit.TranscriptInstrument.taped P J.n
      (watchStep (silent (2^k)) i.val ((A₀).step J hist i)) b s p t I)
      (OwfCommit.TranscriptInstrument.taped P J.n ((B₁).step J₁ hist i) b s p t K)
      z a a := by
  induction p generalizing t with
  | zero =>
    apply after () () ⟨rfl,rfl⟩
    simpa only [Edge.finish,ordinary,List.append_nil] using saved.update i small none (by simp)
  | succ p ih =>
    let msg := P.send J.n b s t
    let ph := AdaptiveVerifierQuery.Phase.reply i.val t msg
    let q := request J hist ph
    have hw : msg.length ≤ U := guard b s t small.length
    have covered : q.encode.length ≤ L :=
      (request_length (J := J) saved
        (reply_length (J := J) i small hw (Trial.limit A₀ J E U))).trans le
    rw [OwfCommit.TranscriptInstrument.taped,OwfCommit.TranscriptInstrument.taped]
    refine Wire.bind ((A₀).reply q) ((B₁).reply (enlarge k q)) _ _ z a ?_ ?_
    · intro r ρ x
      exact Wire.reply (A := A₀) (B := B₁) (q := q) (f := id) (H hist ph covered) a ρ x
    · intro u v eq
      rcases u with _ | u <;> rcases v with _ | v
      · apply after _ _ ⟨rfl,rfl⟩
        simpa only [Edge.finish,ordinary,List.append_nil] using
          saved.update i small (some msg) (fun x hx => (Option.some.inj hx) ▸ hw)
      · cases eq
      · cases eq
      · have ev : u.val = v.val := Option.some.inj eq
        dsimp only
        rw [← ev]
        apply ih
        · exact Edge.snoc A₀ J t small (by omega) msg hw u
        · simp only [List.length_append,List.length_cons,List.length_nil]
          omega
        · intro x y same ok
          apply after _ _ (same.cons _ ev)
          simpa only [Edge.finish,ordinary,List.append_assoc,List.cons_append,List.nil_append] using ok

theorem session (hist : History J.h) (saved : Edge.Saved A₀ J P U hist)
    (i : Fin (entries J.h)) (b : Bool) (s : Option (Bits (P.senderCoins J.n)))
    (I : Edge.Traces A₀ J (P.rounds J.n) → Instrument Ω (J.d * 2^k))
    (K : Edge.Traces B₁ J₁ (P.rounds J.n) → Instrument Ω (J.d * 2^k))
    (z : Ω) (a : Fin (2^k))
    (after : ∀ x y, SameTrace x y → Edge.Saved A₀ J P U (Edge.finish A₀ J hist i [] x) →
      Agrees (I x) (K y) z a a) :
    Agrees (OwfCommit.TranscriptInstrument.session P J.n
      (watchStep (silent (2^k)) i.val ((A₀).step J hist i)) b s I)
      (OwfCommit.TranscriptInstrument.session P J.n ((B₁).step J₁ hist i) b s K)
      z a a := by
  have step (v : Bits (P.senderCoins J.n)) :=
    taped H E guard le hist saved i b v _ [] empty (by simp) I K z a after
  cases s with
  | some v => exact step v
  | none => exact mix_eq _ step

theorem tree (s : Fin (entries J.h) → Option (Bits (P.senderCoins J.n)))
    (b : Fin (entries J.h) → Bool) (ls : List (Fin (entries J.h)))
    (hist : Edge.HistoryFlag J) (saved : Edge.Saved A₀ J P U hist.1)
    (I K : Edge.HistoryFlag J → Instrument Ω (J.d * 2^k)) (z : Ω) (a : Fin (2^k))
    (finish : ∀ t, Edge.Saved A₀ J P U t.1 → Agrees (I t) (K t) z a a) :
    Agrees (OwfCommit.TranscriptInstrument.tree (P := P) (n := J.n)
      (fun i t => watchStep (silent (2^k)) i.val ((A₀).step J t.1 i))
      (Edge.advance A₀ J P) s b ls hist I)
      (OwfCommit.TranscriptInstrument.tree (P := P) (n := J.n)
      (fun i t => (B₁).step J₁ t.1 i)
      (Edge.advance B₁ J₁ P) s b ls hist K) z a a := by
  induction ls generalizing hist with
  | nil => exact finish _ saved
  | cons i ls ih =>
    rw [OwfCommit.TranscriptInstrument.tree,OwfCommit.TranscriptInstrument.tree]
    apply session H E guard le hist.1 saved i
    intro x y same ok
    have e : Edge.advance A₀ J P i hist x = Edge.advance B₁ J₁ P i hist y := by
      unfold Edge.advance Edge.finish
      rw [same.fields,same.stop]
      rfl
    dsimp only
    rw [← e,← same.stop]
    split
    · exact finish _ ok
    · exact ih _ ok

end
end OwfCommit.TranscriptCircuit.Records
