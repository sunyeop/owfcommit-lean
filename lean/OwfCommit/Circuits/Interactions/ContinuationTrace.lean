import OwfCommit.Circuits.Interactions.ContinuationReply

/-!
# From individual action equivalence to the interactive session tree

Use the same relation on public histories as in CircuitAlphabetTrace.
At each incoming message we now substitute the compiled action under
the continuation, without identifying its internal measurement outcomes.
-/
namespace OwfCommit.CircuitContinuation

open ClassicalInteraction GuessCircuitCost HamiltonianProtocol InstrumentComposition
open MatrixGuess MatrixSessionHybrid CircuitModel
open AdaptiveVerifierProgram (History request)
open CompactReceiver (ordinary)
open CircuitAlphabet (SameTrace Context)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 2600

open private OwfCommit.TranscriptInstrument.taped OwfCommit.TranscriptInstrument.session
  OwfCommit.TranscriptInstrument.tree from OwfCommit.Quantum.TranscriptInstrument

abbrev Trace (A : Verifier) (J : Round) (k : ℕ) :=
  PublicTrace (↥(A.messages J.size)) k

def advance (A : Verifier) (P : BitProtocol) (J : Round) (edge : Fin (entries J.h))
    (hist : Context J) (x : Trace A J (P.rounds J.n)) : Context J :=
  (hist.1.advance edge (ordinary _ x),hist.2 || PublicTrace.aborted x)

theorem advance_eq (A : Verifier) (B : Interface) (P : BitProtocol) (J : Round)
    (edge : Fin (entries J.h)) (hist : Context J) {x : Trace A J (P.rounds J.n)}
    {y : CircuitAlphabet.Trace B J (P.rounds J.n)} (e : SameTrace x y) :
    advance A P J edge hist x = CircuitAlphabet.advance B P J edge hist y := by
  rw [advance,CircuitAlphabet.advance,e.fields,e.stop]

namespace Matches

variable {A : Verifier} {B : Interface} (H : Matches A B) {Ω : Type} [Fintype Ω] {r : ℕ}
  (P : BitProtocol) (J : Round)
include H

local notation "leftStep" => A.step J
local notation "rightStep" => (B.retime J.size).step J

theorem taped (hist : History J.h) (edge : Fin (entries J.h)) (bit : Bool)
    (tape : Bits (P.senderCoins J.n)) (k : ℕ) (current : Transcript)
    (I : Trace A J k → Instrument Ω J.d) (K : CircuitAlphabet.Trace B J k → Instrument Ω J.d)
    (z : Ω) (ρ : JointOperator J.d r)
    (next : ∀ x y, SameTrace x y → ∀ σ : JointOperator J.d r,
      (I x).branch z σ = (K y).branch z σ) :
    (OwfCommit.TranscriptInstrument.taped P J.n (leftStep hist edge) bit tape k current I).branch z ρ =
      (OwfCommit.TranscriptInstrument.taped P J.n (rightStep hist edge) bit tape k current K).branch z ρ := by
  induction k generalizing current ρ with
  | zero => exact next () () ⟨rfl,rfl⟩ ρ
  | succ k ih =>
    rw [OwfCommit.TranscriptInstrument.taped,OwfCommit.TranscriptInstrument.taped]
    apply H.reply (request J hist (.reply edge.val current (P.send J.n bit tape current)))
    intro a b E σ
    rcases a with _ | a <;> rcases b with _ | b
    · exact next _ _ ⟨rfl,rfl⟩ σ
    · cases E
    · cases E
    · have same : a.val = b.val := Option.some.inj E
      dsimp only
      rw [same]
      apply ih
      intro x y h
      exact next _ _ (h.cons _ same)

theorem session (hist : History J.h) (edge : Fin (entries J.h)) (bit : Bool)
    (tape : Option (Bits (P.senderCoins J.n)))
    (I : Trace A J (P.rounds J.n) → Instrument Ω J.d)
    (K : CircuitAlphabet.Trace B J (P.rounds J.n) → Instrument Ω J.d)
    (z : Ω) (ρ : JointOperator J.d r)
    (next : ∀ x y, SameTrace x y → ∀ σ : JointOperator J.d r,
      (I x).branch z σ = (K y).branch z σ) :
    (OwfCommit.TranscriptInstrument.session P J.n (leftStep hist edge) bit tape I).branch z ρ =
      (OwfCommit.TranscriptInstrument.session P J.n (rightStep hist edge) bit tape K).branch z ρ := by
  cases tape with
  | some s => exact H.taped P J hist edge bit s _ [] I K z ρ next
  | none =>
    simp only [OwfCommit.TranscriptInstrument.session,mix_branch]
    apply Finset.sum_congr rfl
    intro s _
    rw [H.taped P J hist edge bit s _ [] I K z ρ next]

theorem tree (bits : Fin (entries J.h) → Bool)
    (retained : Fin (entries J.h) → Option (Bits (P.senderCoins J.n)))
    (edges : List (Fin (entries J.h))) (hist : Context J)
    (I K : Context J → Instrument Ω J.d) (z : Ω) (ρ : JointOperator J.d r)
    (finish : ∀ h (σ : JointOperator J.d r), (I h).branch z σ = (K h).branch z σ) :
    (OwfCommit.TranscriptInstrument.tree (P := P) (n := J.n)
      (fun i h => leftStep h.1 i) (advance A P J) retained bits edges hist I).branch z ρ =
    (OwfCommit.TranscriptInstrument.tree (P := P) (n := J.n)
      (fun i h => rightStep h.1 i) (CircuitAlphabet.advance B P J) retained bits edges hist K).branch z ρ := by
  induction edges generalizing hist ρ with
  | nil => exact finish _ _
  | cons edge tail ih =>
    rw [OwfCommit.TranscriptInstrument.tree,OwfCommit.TranscriptInstrument.tree]
    apply H.session P J hist.1 edge
    intro x y eq σ
    dsimp only
    rw [advance_eq A B P J edge hist eq,eq.stop]
    split
    · exact finish _ _
    · exact ih _ _

end Matches
end
end OwfCommit.CircuitContinuation
