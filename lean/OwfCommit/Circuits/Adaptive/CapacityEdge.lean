import OwfCommit.Circuits.Interactions.ContinuationVerifier
import OwfCommit.Transcripts.Encoding.Edge

/-!
# A path bound for the native adaptive verifier's replies

The measured source labels each reply using the alphabet determined
by the public round size, including the private dimension. The bound
applies before any compilation and counts the last incoming message
even when the verifier aborts in place of a reply.
-/
namespace OwfCommit.AdaptiveVerifier.Log
open ClassicalInteraction GuessCircuitCost MatrixGuess MatrixSessionHybrid InstrumentComposition
open TranscriptBridge AdaptiveVerifierProgram TranscriptBuffer
open CircuitContinuation (Verifier)
open CompactReceiver (ordinary)
open RoundScheduleTraffic (Small Table Guard empty)
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.TranscriptInstrument.taped OwfCommit.TranscriptInstrument.session
  OwfCommit.TranscriptInstrument.tree from OwfCommit.Quantum.TranscriptInstrument

variable (V : Verifier) (J : Round) {P : BitProtocol} {U T : ℕ}
  {Ω : Type} [Fintype Ω]

abbrev Responses := ↥(V.messages J.size)
abbrev Traces (k : ℕ) := PublicTrace (Responses V J) k
abbrev Saved (P : BitProtocol) (U : ℕ) := Table (h := J.h) U (V.cap J.size) (P.rounds J.n)
abbrev Current (P : BitProtocol) (U : ℕ) := Small U (V.cap J.size) (P.rounds J.n)
abbrev HistoryFlag := History J.h × Bool

def cost (U : ℕ) := 10 + 2*(entries J.h + U + V.cap J.size)

theorem response_width (x : Responses V J) : x.val.length ≤ V.cap J.size := by
  obtain ⟨⟨l,z⟩,_,eq⟩ := Finset.mem_image.mp x.property
  rw [← eq,List.length_ofFn]
  exact Nat.le_of_lt_succ l.isLt

def finish (H : History J.h) (i : Fin (entries J.h)) (t : Transcript)
    {k : ℕ} (x : Traces V J k) : History J.h :=
  H.advance i (t ++ (ordinary k x).1,(ordinary k x).2)

def advance (P : BitProtocol) (i : Fin (entries J.h)) (H : HistoryFlag J)
    (x : Traces V J (P.rounds J.n)) : HistoryFlag J :=
  (finish V J H.1 i [] x,H.2 || PublicTrace.aborted x)

theorem snoc (t : Transcript) (h : Current V J P U t) (room : t.length < P.rounds J.n)
    (w : Message) (width : w.length ≤ U) (x : Responses V J) :
    Current V J P U (t ++ [(w,x.val)]) := by
  refine ⟨by simpa using room,?_⟩
  intro y hy
  rw [List.mem_append,List.mem_singleton] at hy
  rcases hy with hy | rfl
  · exact h.widths _ hy
  · exact ⟨width,response_width V J x⟩

theorem exchange (i : Fin (entries J.h)) (w : Message) (width : w.length ≤ U)
    (o : Option (Responses V J)) :
    (packet (.exchange i.val w (o.map Subtype.val))).length ≤ cost V J U := by
  rw [packet_length,payload,cost]
  have h : (o.map Subtype.val |>.getD []).length ≤ V.cap J.size := by
    cases o with
    | none => exact Nat.zero_le _
    | some x => exact response_width V J x
  have edge := i.isLt
  omega

variable (guard : Guard P J.n U)
include guard

theorem taped (H : History J.h) (saved : Saved V J P U H) (i : Fin (entries J.h))
    (b : Bool) (s : Bits (P.senderCoins J.n)) (k : ℕ) (t : Transcript)
    (small : Current V J P U t) (room : t.length+k ≤ P.rounds J.n)
    (K : Traces V J k → Family Ω J.d) (z : Ω)
    (next : ∀ x, Saved V J P U (finish V J H i t x) → Within (K x) z T) :
    Within (d := J.d) (fun m δ => OwfCommit.TranscriptInstrument.taped P J.n
      (watchStep δ i.val (V.step J H i)) b s k t (fun x => K x m δ)) z
      (k*cost V J U+T) := by
  induction k generalizing t with
  | zero =>
    rw [Nat.zero_mul,zero_add]
    apply next ()
    simpa only [finish,ordinary,List.append_nil] using saved.update i small none (by simp)
  | succ k ih =>
    let S := V.step J H i
    let w := P.send J.n b s t
    have hw : w.length ≤ U := guard b s t small.length
    let ev := fun o : Option (Responses V J) => Event.exchange i.val w (o.map Subtype.val)
    let rest : Option (Responses V J) → Family Ω J.d := fun o m δ =>
      match o with
      | none => K (w,none) m δ
      | some x => OwfCommit.TranscriptInstrument.taped P J.n (watchStep δ i.val S)
          b s k (t ++ [(w,x.val)]) (fun v => K (w,some (x,v)) m δ)
    have eq : (fun m (δ : Update m) => OwfCommit.TranscriptInstrument.taped P J.n
        (watchStep δ i.val (V.step J H i)) b s (k+1) t (fun x => K x m δ)) =
        (fun m (δ : Update m) => thenBranch
          (monitor (fun o => δ (ev o)) (S.instrument t w)) (fun o => rest o m δ)) := by
      funext m δ
      rw [OwfCommit.TranscriptInstrument.taped]
      apply congrArg (thenBranch ((watchStep δ i.val S).instrument t w))
      funext o
      cases o <;> rfl
    rw [eq,Nat.succ_mul,Nat.add_comm (k * _),Nat.add_assoc]
    refine Within.bind (K := rest) (z := z)
      (fun o => Within.one (S.instrument t w) ev o (exchange V J i w hw o)) ?_
    intro o
    cases o with
    | none =>
      have valid : Saved V J P U (finish V J H i t (k := k+1) (w,none)) := by
        simpa only [finish,ordinary,List.append_nil] using
          saved.update i small (some w) (fun m h => (Option.some.inj h) ▸ hw)
      exact (next _ valid).mono (Nat.le_add_left ..)
    | some x =>
      refine ih (t ++ [(w,x.val)]) (snoc V J t small (by omega) w hw x)
        (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)
        (fun v => K (w,some (x,v))) ?_
      intro v ok
      apply next
      simpa only [finish,ordinary,List.append_assoc,List.cons_append,List.nil_append] using ok

theorem session (H : History J.h) (saved : Saved V J P U H) (i : Fin (entries J.h))
    (b : Bool) (s : Option (Bits (P.senderCoins J.n)))
    (K : Traces V J (P.rounds J.n) → Family Ω J.d) (z : Ω)
    (next : ∀ x, Saved V J P U (finish V J H i [] x) → Within (K x) z T) :
    Within (d := J.d) (fun m δ => OwfCommit.TranscriptInstrument.session P J.n
      (watchStep δ i.val (V.step J H i)) b s (fun x => K x m δ)) z
      (P.rounds J.n*cost V J U+T) := by
  have fixed (a : Bits (P.senderCoins J.n)) :=
    taped V J guard H saved i b a _ [] empty (by simp) K z next
  cases s with
  | some s => exact fixed s
  | none => exact Within.mix (PMF.uniformOfFintype _) fixed

theorem tree (s : Fin (entries J.h) → Option (Bits (P.senderCoins J.n)))
    (b : Fin (entries J.h) → Bool) (ls : List (Fin (entries J.h)))
    (H : HistoryFlag J) (saved : Saved V J P U H.1)
    (K : HistoryFlag J → Family Ω J.d) (z : Ω)
    (next : ∀ t, Saved V J P U t.1 → Within (K t) z T) :
    Within (d := J.d) (fun m δ => OwfCommit.TranscriptInstrument.tree (P := P) (n := J.n)
      (fun i t => watchStep δ i.val (V.step J t.1 i))
      (advance V J P) s b ls H (fun t => K t m δ)) z
      (ls.length * (P.rounds J.n * cost V J U) + T) := by
  induction ls generalizing H with
  | nil =>
    rw [List.length_nil,Nat.zero_mul,zero_add]
    exact next _ saved
  | cons i ls ih =>
    let more : Traces V J (P.rounds J.n) → Family Ω J.d := fun x m δ =>
      if PublicTrace.aborted x then K (advance V J P i H x) m δ
      else OwfCommit.TranscriptInstrument.tree (P := P) (n := J.n)
        (fun j t => watchStep δ j.val (V.step J t.1 j)) (advance V J P) s b ls
        (advance V J P i H x) (fun t => K t m δ)
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm (ls.length * _),Nat.add_assoc]
    refine session V J guard H.1 saved i (b i) (s i) more z ?_
    intro x ok
    by_cases e : PublicTrace.aborted x = true
    · simp only [more,ite_eq_left e]
      exact (next _ ok).mono (Nat.le_add_left ..)
    · simp only [more,ite_eq_right e]
      exact ih _ ok

end
end OwfCommit.AdaptiveVerifier.Log
