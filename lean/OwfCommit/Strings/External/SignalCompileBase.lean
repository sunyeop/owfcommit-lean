import OwfCommit.Strings.External.SignalBootBase

/-!
# The sender interface after sampling an initial classical input

Only the initial call changes. All later operations act on the
recorded transcript, classical control and joint private state.
-/
namespace OwfCommit.PublicLength

open LengthSession (Arms after)
open StringCommitment (Sender Memory Cut step)
open SharedOpeningProgram (Hardware sourcePhysical)
open ArgumentImplementationCode (Block)
open ArgumentImplementationPad (extend)
open ArgumentImplementationPhysical (circuit)
open ArgumentImplementationOutside (terminal)
open OpeningMixture (score)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 990000
set_option maxRecDepth 2800

variable {U : ℕ → ℕ}

structure Implements (P : BitProtocol) (A : Sender U) (arm : Arms A) (n : ℕ)
    (B : Hardware) (k : ℕ) (seed : Block (A.width n+k)) : Prop where
  source : sourcePhysical B n = ⟨A.width n+k,seed.word⟩
  first : let C := circuit B n ⟨A.width n+k,seed.word⟩
          (C.send 0 [] []).run C.initial = (StringCommitment.choose U n).bind fun s => startAt P A n s k
  send : ∀ {j} (q : Cut P A n j), 0 < j → j < P.rounds n → ∀ ρ : Memory A n,
    let C := circuit B n ⟨A.width n+k,seed.word⟩
    (C.send j q.t q.bytes).run (extend (A.width n) k ρ) = step P A n k q ρ
  finish : ∀ (q : Cut P A n (P.rounds n)) (ρ : Memory A n) (b : Bool),
    score (terminal B n (2^(A.width n+k)) q.t q.bytes
      (extend (A.width n) k ρ)) P n b = after P A arm n q ρ b

end
end OwfCommit.PublicLength
