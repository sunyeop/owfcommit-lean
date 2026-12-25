import V19FreshProofTrial
import V19FreshProofSupport
import V19GuessProofSize

/-! The two consumers of an independently sampled post-mask call
share the same new receiver coins and the same sender continuation. -/
namespace OwfCommit.V19FreshProofBound

open ClassicalInteraction NativeSenderOpening TwoPhaseCommitment ProverInstruments V19PublicKey V19KeyInjection
open V19FlowProofPlan (Plan eval)
open V19MotionProof (Exact)
open V19GaugeProof (Run)
open V19UniformSender (memory width interpreter)
open V19FreshProofDraw (Fits sample sample_exact target)
open V19FreshProofPost (after after_exact)
open V19TrialDilation (Terminal destination)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 2600
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] V19Grid.schedule
variable {X : Type} [Fintype X]
  {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (A : V19UniformSender.Program)
  (n : ℕ) (i : Fin ((V19Grid.schedule I.wire f).copies.count n))
  (h : (V19Grid.schedule I.wire f).normal n = true)
  {k s : ℕ} (bound : A.gates.fuel n ≤ k) (fit : Fits I f n i h k)

open V19GuessProofPrefix (Place step span)
open V19GuessProofSize (sizeOfPlace sizeOfRecord increment)
open V19RoutineProofTrace (record)
open V19FreshProofTrial (tail length fixed trial)
local notation "S" => V19Grid.schedule I.wire f
local notation "R" => V19Abort.rule I.wire f
local notation "P₀" => V19PublicTheorem.protocol I.wire f
local notation "C₀" => interpreter.circuit P₀ A n
local notation "coins" => Tape S n
local notation "maskAt" => V19BranchExecution.answerAt S n i

def cap (L : ℕ) :=
  2*L + 2 + (16 + 4*L + 4*V19HonestReplyWidth.bound I.wire d n) + L +
    increment I d A n + (P₀).rounds n * increment I d A n

variable (L : ℕ) (t : Transcript) (mask c : Message)
   (ht : (record t).length ≤ L) (hm : mask.length ≤ L) (hc : c.length ≤ L)

include ht hm hc in
theorem reached (a : coins) (bits row : List (Bits k)) (u : Transcript) (v : Message)
    (eq : (span P₀ A n k ((R).valid n) a (maskAt+1)
      ((step P₀ A n k ((R).valid n) a maskAt
        (V19GuessProofRoot.start S R n a t mask c)).output bits)
      (tail I f R n i)).output row = some (u,v)) :
    (record u).length + v.length ≤ cap I f A n L := by
  let start := V19GuessProofRoot.start S R n a t mask c
  have h₀ := V19GuessProofSize.launch I f n a t mask c
  have h₁ := V19GuessProofSize.one I f A n k a maskAt start bits
  have h₂ := V19GuessProofSize.many I f A n k a (maskAt+1)
    ((step P₀ A n k ((R).valid n) a maskAt start).output bits) (tail I f R n i) row
  rw [eq,V19GuessProofSize.live] at h₂
  have h₃ : tail I f R n i * increment I d A n ≤ (P₀).rounds n * increment I d A n :=
    Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  unfold cap
  unfold start at h₁ h₂
  unfold sizeOfRecord at h₀ h₂
  omega

variable (abort : X)
  (last : Tape (V19Grid.schedule I.wire f) n → Transcript → Message → Run X (memory A n) k s)

include ht hm hc in
theorem fixed_exact (B : Terminal (C := C₀) (P := P₀) (n := n) (X := X))
    (ok : ∀ a t c, (record t).length + c.length ≤ cap I f A n L →
      Exact (Function.Embedding.refl _) (last a t c).plan s (B a t c))
    (a : coins) :
    Exact (Function.Embedding.refl _) (fixed I f R A n i bound abort last t mask c a).plan
      (1+(tail I f R n i+s))
      (V19HeavyPostMask.instrument (C := C₀) I f R n i abort B a t mask c) := by
  refine V19FreshProofSupport.supported P₀ A n k ((R).valid n) a bound abort (last a)
    maskAt (maskAt+1) (tail I f R n i) (V19GuessProofRoot.start S R n a t mask c) B ?_
  intro bits _ row _ u v eq
  exact ok a u v (reached I f A n i L t mask c ht hm hc a bits row u v eq)

include ht hm hc in
theorem exact (B : Terminal (C := C₀) (P := P₀) (n := n) (X := X))
    (ok : ∀ a t c, (record t).length + c.length ≤ cap I f A n L →
      Exact (Function.Embedding.refl _) (last a t c).plan s (B a t c)) :
    Exact (Function.Embedding.refl _) (trial I f R A n i h bound fit abort last t mask c).plan
      (length I f R n i s)
      (target I f n i h (fun a => V19HeavyPostMask.instrument (C := C₀) I f R n i abort B a t mask c)) :=
  sample_exact I f n i h fit _ _ (fixed_exact I f A n i bound L t mask c ht hm hc abort last B ok)

variable (impl : V19InstrumentReflection.Implementation (interpreter.circuit
   (V19PublicTheorem.protocol I.wire f) A n)) (sign : Bool) (positive : 1 ≤ n)

include ht hm hc in
theorem root
    (last : coins → Transcript → Message → Run (Option (Bits (F.width n))) (memory A n) k s)
    (ok : ∀ a t c, (record t).length + c.length ≤ cap I f A n L →
      Exact (Function.Embedding.refl _) (last a t c).plan s
      (V19TrialDilation.nativeTerminal I f C₀ R n i impl sign positive a t c)) :
    Exact (Function.Embedding.refl _) (trial I f R A n i h bound fit none last t mask c).plan
      (length I f R n i s)
      (V19PrivateRootTrial.instrument I f C₀ R n i h impl sign positive t mask c) :=
  exact I f A n i h bound fit L t mask c ht hm hc none last
    (V19TrialDilation.nativeTerminal I f C₀ R n i impl sign positive) ok

include ht hm hc in
theorem source (z : Fin (memory A n))
    (last : coins → Transcript → Message → Run (V19HeavyFreshTrial.Opened I f n) (memory A n) k s)
    (ok : ∀ a t c, (record t).length + c.length ≤ cap I f A n L →
      Exact (Function.Embedding.refl _) (last a t c).plan s
      (V19HeavyFreshTrial.terminal I f C₀ R n i h impl sign positive z a t c)) :
    Exact (Function.Embedding.refl _) (trial I f R A n i h bound fit none last t mask c).plan
      (length I f R n i s)
      (V19HeavyFreshTrial.fresh I f C₀ R n i h impl sign positive z t mask c) :=
  exact I f A n i h bound fit L t mask c ht hm hc none last
    (V19HeavyFreshTrial.terminal I f C₀ R n i h impl sign positive z) ok

end
end OwfCommit.V19FreshProofBound
