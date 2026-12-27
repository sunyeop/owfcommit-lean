import OwfCommit.Transcripts.Simulation.TerminalHistory

/-!
# Moving all exchange writes to the end of each round

The two experiments have the same measured branches. After the first
few calls the early log has advanced, and the pending log is still at
its initial value. The continuation hypothesis records this difference.
-/
namespace OwfCommit.TranscriptBridge.Terminal
open ClassicalInteraction MatrixGuess InstrumentComposition MatrixSessionHybrid
open AdaptiveVerifierProgram (History)
open CompactReceiver (ordinary)
open CircuitModel (Interface)
open GuessCircuitCost (Round)
open TranscriptBuffer
noncomputable section
set_option maxHeartbeats 380000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.TranscriptInstrument.taped OwfCommit.TranscriptInstrument.session
  OwfCommit.TranscriptInstrument.tree from OwfCommit.Quantum.TranscriptInstrument

variable {Ω Ξ : Type} [Fintype Ω] [Fintype Ξ] {d m n : ℕ}

/-- Compare a branch after immediate writes starting from `a` with a
branch using deferred writes starting from `b`. The private and reference
input is the same in both experiments. -/
def Agrees (I K : Instrument Ω (d*m)) (z : Ω) (a b : Fin m) : Prop :=
  ∀ (r : ℕ) (ρ : JointOperator d r), I.branch z (attach a ρ) = K.branch z (attach b ρ)

theorem next {a b : Fin m} {z : Ξ} {f g : Ω → Fin m → Fin m} {I : Instrument Ω d}
    {L K : Ω → Instrument Ξ (d*m)} (after : ∀ o, Agrees (L o) (K o) z (f o a) (g o b)) :
    Agrees (thenBranch (monitor f I) L) (thenBranch (monitor g I) K) z a b := by
  intro r ρ
  rw [thenBranch_branch,thenBranch_branch]
  apply Finset.sum_congr rfl
  intro o _
  rw [monitor_attach,monitor_attach]
  exact after o r _

theorem mix_eq {a b : Fin m} {z : Ξ} (μ : PMF Ω)
    {L K : Ω → Instrument Ξ (d*m)} (after : ∀ o, Agrees (L o) (K o) z a b) :
    Agrees (mix μ L) (mix μ K) z a b := by
  intro r ρ
  rw [mix_branch,mix_branch]
  apply Finset.sum_congr rfl
  intro o _
  rw [after o r ρ]

def silent (m : ℕ) : Update m := fun _ => id

variable (δ : Update m) {P : BitProtocol}

theorem taped (i : ℕ) (S : Step d) (b : Bool) (s : Bits (P.senderCoins n))
    (k : ℕ) (t : Transcript) (L K : PublicTrace (↥S.messages) k → Instrument Ω (d*m))
    (z : Ω) (a c : Fin m)
    (after : ∀ x, Agrees (L x) (K x) z (feed δ a (part i x)) c) :
    Agrees (OwfCommit.TranscriptInstrument.taped P n (watchStep δ i S) b s k t L)
      (OwfCommit.TranscriptInstrument.taped P n (watchStep (silent m) i S) b s k t K)
      z a c := by
  induction k generalizing t a with
  | zero => exact after ()
  | succ k ih =>
    rw [OwfCommit.TranscriptInstrument.taped,OwfCommit.TranscriptInstrument.taped]
    apply next
    intro o
    cases o with
    | none => exact after (P.send n b s t,none)
    | some x =>
      let w := P.send n b s t
      intro r ρ
      exact ih (t ++ [(w,x.val)])
        (fun v => L (w,some (x,v))) (fun v => K (w,some (x,v)))
        (δ (.exchange i w (some x.val)) a) (fun v => after (w,some (x,v))) r ρ

theorem session (i : ℕ) (S : Step d) (b : Bool) (s : Option (Bits (P.senderCoins n)))
    (L K : PublicTrace (↥S.messages) (P.rounds n) → Instrument Ω (d*m))
    (z : Ω) (a c : Fin m)
    (after : ∀ x, Agrees (L x) (K x) z (feed δ a (part i x)) c) :
    Agrees (OwfCommit.TranscriptInstrument.session P n (watchStep δ i S) b s L)
      (OwfCommit.TranscriptInstrument.session P n (watchStep (silent m) i S) b s K)
      z a c := by
  cases s with
  | some s => exact taped (P := P) (n := n) δ i S b s _ [] L K z a c after
  | none => exact mix_eq _ fun s => taped (P := P) (n := n) δ i S b s _ [] L K z a c after

variable (A : Interface) (J : Round)

/-- At a terminal continuation, both successful and stopped histories
encode the chronological list of exchanges, including the last incoming
packet of a session which terminated without a reply. -/
theorem tree (s : Fin (entries J.h) → Option (Bits (P.senderCoins J.n)))
    (b : Fin (entries J.h) → Bool) (ls : List (Fin (entries J.h)))
    (H : History J.h) (live : Live H ls)
    (L K : Edge.HistoryFlag J → Instrument Ω (J.d*m)) (z : Ω) (a : Fin m)
    (finish : ∀ t : Edge.HistoryFlag J, Limited J.h t.1.stopped → t.1.stopped.isSome = t.2 →
      Agrees (L t) (K t) z (feed δ a (history t.1)) a) :
    Agrees (OwfCommit.TranscriptInstrument.tree (P := P) (n := J.n)
      (fun i t => watchStep δ i.val (A.step J t.1 i))
      (Edge.advance A J P) s b ls (H,false) L)
      (OwfCommit.TranscriptInstrument.tree (P := P) (n := J.n)
      (fun i t => watchStep (silent m) i.val (A.step J t.1 i))
      (Edge.advance A J P) s b ls (H,false) K) z (feed δ a (history H)) a := by
  induction ls generalizing H with
  | nil => exact finish (H,false) (by simp [Limited,live.1]) (by simp [live.1])
  | cons i ls ih =>
    rw [OwfCommit.TranscriptInstrument.tree,OwfCommit.TranscriptInstrument.tree]
    apply session (P := P) (n := J.n) δ i.val (A.step J H i)
    intro x
    obtain ⟨advanceLog,safe,flag,cont⟩ := advance live x
    rw [← feed_append,← advanceLog]
    by_cases e : PublicTrace.aborted x = true
    · rw [ite_eq_left e,ite_eq_left e]
      exact finish _ safe flag
    · rw [ite_eq_right e,ite_eq_right e]
      have off : PublicTrace.aborted x = false := Bool.eq_false_iff.mpr e
      simp only [Edge.advance,Bool.false_or,off]
      exact ih _ (cont e)

end
end OwfCommit.TranscriptBridge.Terminal
