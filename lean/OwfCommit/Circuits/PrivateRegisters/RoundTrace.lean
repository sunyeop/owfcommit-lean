import OwfCommit.Circuits.PrivateRegisters.RoundBlock
import OwfCommit.Circuits.GateLists.AlphabetTrace

/-!
# The aborting commitment tree

The sender uses the same tape and graph bit on both sides. With a
positive message count the first incoming packet is recorded even
though the receiver supplies no reply. A zero-round protocol proceeds
to the next edge, so the challenge can still be reached.
-/
namespace OwfCommit.PrivateDimension

open ClassicalInteraction InstrumentComposition GuessCircuitCost HamiltonianProtocol
open MatrixGuess MatrixSessionHybrid SequentialSoundness
open CircuitModel (Interface)
open TranscriptBridge (Update watchStep)
open AdaptiveVerifierProgram (History)
open CircuitAlphabet (Trace SameTrace Context advance)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
set_option maxRecDepth 2700

open private OwfCommit.TranscriptInstrument.taped OwfCommit.TranscriptInstrument.session
  OwfCommit.TranscriptInstrument.tree from OwfCommit.Quantum.TranscriptInstrument

variable {d e r t m n h : ℕ} {a b : Fin d × Fin r} {x y : Fin e × Fin t}
  {σ : JointOperator (d*m) r} {τ : JointOperator (e*m) t}
  {A B : Interface} (hd : Stops A d) (he : Stops B e)
  (δ : Update m) (P : BitProtocol) (G : Graph h) (i : Fin (logSquaredRounds n))
  {Ω : Type} [Fintype Ω]

local notation "J" => (⟨n,h,G,d,i⟩ : Round)
local notation "L" => (⟨n,h,G,e,i⟩ : Round)
local notation "leftStep" => (fun (H : History h) (j : Fin (entries h)) =>
  watchStep δ j.val ((A.retime (J).size).step J H j))
local notation "rightStep" => (fun (H : History h) (j : Fin (entries h)) =>
  watchStep δ j.val ((B.retime (L).size).step L H j))

include hd he

private theorem taped (H : History h) (j : Fin (entries h)) (bit : Bool)
    (s : Bits (P.senderCoins n)) (k : ℕ)
    (I : Trace A J k → Instrument Ω (d*m)) (K : Trace B L k → Instrument Ω (e*m))
    (z : Ω) (same : SameBlock a b x y σ τ)
    (next : ∀ u v, SameTrace u v → ∀ σ τ, SameBlock a b x y σ τ →
      SameBlock a b x y ((I u).branch z σ) ((K v).branch z τ)) :
    SameBlock a b x y
      ((OwfCommit.TranscriptInstrument.taped P n (leftStep H j) bit s k [] I).branch z σ)
      ((OwfCommit.TranscriptInstrument.taped P n (rightStep H j) bit s k [] K).branch z τ) := by
  cases k with
  | zero => exact next () () ⟨rfl,rfl⟩ _ _ same
  | succ k =>
    rw [OwfCommit.TranscriptInstrument.taped,OwfCommit.TranscriptInstrument.taped,
      Stops.exchange J δ hd,Stops.exchange L δ he]
    let w := P.send n bit s []
    exact next (w,none) (w,none) ⟨rfl,rfl⟩ _ _ (same.updated (δ (.exchange j.val w none)))

private theorem session (H : History h) (j : Fin (entries h)) (bit : Bool)
    (s : Option (Bits (P.senderCoins n)))
    (I : Trace A J (P.rounds n) → Instrument Ω (d*m))
    (K : Trace B L (P.rounds n) → Instrument Ω (e*m))
    (z : Ω) (same : SameBlock a b x y σ τ)
    (next : ∀ u v, SameTrace u v → ∀ σ τ, SameBlock a b x y σ τ →
      SameBlock a b x y ((I u).branch z σ) ((K v).branch z τ)) :
    SameBlock a b x y
      ((OwfCommit.TranscriptInstrument.session P n (leftStep H j) bit s I).branch z σ)
      ((OwfCommit.TranscriptInstrument.session P n (rightStep H j) bit s K).branch z τ) := by
  have fixed (u : Bits (P.senderCoins n)) :=
    taped hd he δ P G i H j bit u _ I K z same next
  cases s with
  | some u => exact fixed u
  | none =>
    simp only [OwfCommit.TranscriptInstrument.session]
    exact SameBlock.mix _ _ _ _ fixed

theorem tree (bits : Fin (entries h) → Bool)
    (retained : Fin (entries h) → Option (Bits (P.senderCoins n)))
    (edges : List (Fin (entries h))) (H : Context J)
    (I : Context J → Instrument Ω (d*m)) (K : Context L → Instrument Ω (e*m))
    (z : Ω) (same : SameBlock a b x y σ τ)
    (finish : ∀ H σ τ, SameBlock a b x y σ τ →
      SameBlock a b x y ((I H).branch z σ) ((K H).branch z τ)) :
    SameBlock a b x y
      ((OwfCommit.TranscriptInstrument.tree (P := P) (n := n)
        (fun j v => leftStep v.1 j) (advance A P J) retained bits edges H I).branch z σ)
      ((OwfCommit.TranscriptInstrument.tree (P := P) (n := n)
        (fun j v => rightStep v.1 j) (advance B P L) retained bits edges H K).branch z τ) := by
  induction edges generalizing H σ τ with
  | nil => exact finish H _ _ same
  | cons j tail ih =>
    rw [OwfCommit.TranscriptInstrument.tree,OwfCommit.TranscriptInstrument.tree]
    apply session hd he δ P G i H.1 j _ _ _ _ _ same
    intro u v eq ρ θ ok
    have step : advance A P J j H u = advance B P L j H v := by
      rw [advance,advance,eq.fields,eq.stop]
    dsimp only
    rw [step,eq.stop]
    split
    · exact finish _ _ _ ok
    · exact ih _ ok

end
end OwfCommit.PrivateDimension
