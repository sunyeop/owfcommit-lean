import OwfCommit.Arguments.Verifiers.InputSizedVerifier
import OwfCommit.Circuits.AdaptiveControl.AdaptiveCompilerScope

/-! When no query can load a supported block, entire sessions leave the state and reference unchanged, including stopped edges. -/
namespace OwfCommit.RejectedRoundSession

open ClassicalInteraction GuessCircuitCost HamiltonianProtocol InstrumentComposition
open Matrix MatrixGuess VerifiedSimulation AdaptivePath AdaptiveVerifierProgram
open AdaptiveFairDraw (Follows follows_leaf follows_bind bit_law bits_law vector_law permutation_law)
open AdaptiveVerifierTree (taped session protocol Context marked closeRound trial trialAtPermutation
  branchTree matchedTree replyCall challengeCall terminalCall)
open InputSizedVerifier (reclock)
open scoped BigOperators Classical ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def Supported (A : Program) (J : Round) : Prop :=
  2 ^ Nat.clog 2 J.d = J.d ∧ Nat.clog 2 J.d ≤ A.gates.fuel J.size

instance (A : Program) (J : Round) : Decidable (Supported A J) := by unfold Supported; infer_instance

def Silent (A : Program) (J : Round) : Prop :=
  ∀ hist phase, load A (request J hist phase) = none

theorem refused {A : Program} {J : Round} (h : ¬ Supported A J) : Silent (reclock A J.size) J := by
  intro hist phase
  cases ready : load (reclock A J.size) (request J hist phase) with
  | none => rfl
  | some W =>
    apply False.elim
    apply h
    refine ⟨load_supported _ _ ready,?_⟩
    have cost := AdaptiveCompilerScope.load_retained_width _ _ ready
    rw [InputSizedVerifier.gate_fuel] at cost
    exact cost

theorem erase {α β : Type} [Fintype α] {d : ℕ} {T : Tree α d} {U : α → Tree β d}
    {μ : PMF α} {ν : PMF β} (first : Follows T μ) (rest : ∀ x, Follows (U x) ν) :
    Follows (T.bind U) ν := by
  intro r o σ
  simpa only [PMF.bind_const] using follows_bind (ν := fun _ => ν) first rest o σ

variable {A : Program} {J : Round} (silent : Silent A J) (P : BitProtocol)
  (hist : History J.h) (e : Fin (entries J.h)) (b : Bool)

include silent in
theorem conversation (s : Bits (P.senderCoins J.n)) (k : ℕ) (t : Transcript)
    (next : PublicTrace (↥(alphabet A J.n)) k → Tree Bool J.d)
    (z : Bool) (rest : ∀ x, Follows (next x) (PMF.pure z)) :
    Follows (taped A P J hist e b s k t next) (PMF.pure z) := by
  cases k with
  | zero => exact rest ()
  | succ k =>
    rw [taped]
    rw [replyCall,silent _ _,Tree.bind]
    exact rest _

include silent in
theorem edge (s : Option (Bits (P.senderCoins J.n)))
    (next : PublicTrace (↥(alphabet A J.n)) (P.rounds J.n) → Tree Bool J.d)
    (z : Bool) (rest : ∀ x, Follows (next x) (PMF.pure z)) :
    Follows (session A P J hist e b s next) (PMF.pure z) := by
  cases s with
  | some v => exact conversation silent P hist e b v _ _ _ z rest
  | none =>
    rw [session]
    exact erase (bits_law _ _) (fun v => conversation silent P hist e b v _ _ _ z rest)

include silent in
theorem edges (bits : Fin (entries J.h) → Bool)
    (s : Fin (entries J.h) → Option (Bits (P.senderCoins J.n)))
    (es : List (Fin (entries J.h))) (start : Context J) (finish : Context J → Tree Bool J.d)
    (z : Bool) (rest : ∀ x, Follows (finish x) (PMF.pure z)) :
    Follows (protocol A P J bits s es start finish) (PMF.pure z) := by
  induction es generalizing start with
  | nil => exact rest _
  | cons i es ih =>
    rw [protocol]
    apply edge silent
    intro trace
    dsimp only
    split
    · exact rest _
    · exact ih _

end

end OwfCommit.RejectedRoundSession
