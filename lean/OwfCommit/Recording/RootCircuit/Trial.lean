import OwfCommit.Recording.RootCircuit.Draw

/-! The two consumers of an independently sampled post-mask call
share the same new receiver coins and the same sender continuation. -/
namespace OwfCommit.RootCircuitTrial

open ClassicalInteraction NativeSenderOpening TwoPhaseCommitment ProverInstruments PublicHashKey KeyInjection
open MeasuredProgramPlan (Plan eval)
open RepairOperation (Exact)
open TrialSubspace (Run)
open SenderMachine (memory width interpreter)
open RootCircuitDraw (Fits sample sample_exact target)
open RootCircuitPost (after after_exact)
open TrialDilation (Terminal destination)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 2600
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] ProtocolGrid.schedule
variable {X : Type} [Fintype X]
  {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (R : PublicStop.Rule) (A : SenderMachine.Program)
  (n : ℕ) (i : Fin ((ProtocolGrid.schedule I.wire f).copies.count n))
  (h : (ProtocolGrid.schedule I.wire f).normal n = true)
  {k s : ℕ} (bound : A.gates.fuel n ≤ k) (fit : Fits I f n i h k)

local notation "S" => ProtocolGrid.schedule I.wire f
local notation "P₀" => R.protocol (S).copies.protocol
local notation "C₀" => interpreter.circuit P₀ A n
local notation "coins" => Tape S n
local notation "maskAt" => BranchExecution.answerAt S n i

abbrev tail := (P₀).rounds n - (maskAt + 1)

abbrev length (ℓ : ℕ) := 1+(1+(1+(1+(tail I f R n i + ℓ))))

variable (abort : X)
  (last : Tape (ProtocolGrid.schedule I.wire f) n → Transcript → Message → Run X (memory A n) k s)
  (t : Transcript) (mask c : Message)

def fixed (a : coins) : Run X (memory A n) k (1+(tail I f R n i + s)) :=
  after P₀ A n k (R.valid n) a abort (last a) maskAt (maskAt+1) (tail I f R n i)
    (destination (C := C₀) (P := P₀) (n := n) (R.valid n) a t (some (mask,c))) bound

def trial : Run X (memory A n) k (length I f R n i s) :=
  sample I f n i h fit (fixed I f R A n i bound abort last t mask c)

theorem fixed_exact (B : Terminal (C := C₀) (P := P₀) (n := n) (X := X))
    (ok : ∀ a t c, Exact (Function.Embedding.refl _) (last a t c).plan s (B a t c))
    (a : coins) :
    Exact (Function.Embedding.refl _) (fixed I f R A n i bound abort last t mask c a).plan
      (1+(tail I f R n i+s))
      (HeavyPostMask.instrument (C := C₀) I f R n i abort B a t mask c) :=
  after_exact P₀ A n k (R.valid n) a bound abort (last a) maskAt (maskAt+1) (tail I f R n i)
    (destination (C := C₀) (P := P₀) (n := n) (R.valid n) a t (some (mask,c))) B (ok a)

theorem exact (B : Terminal (C := C₀) (P := P₀) (n := n) (X := X))
    (ok : ∀ a t c, Exact (Function.Embedding.refl _) (last a t c).plan s (B a t c)) :
    Exact (Function.Embedding.refl _) (trial I f R A n i h bound fit abort last t mask c).plan
      (length I f R n i s)
      (target I f n i h (fun a => HeavyPostMask.instrument (C := C₀) I f R n i abort B a t mask c)) :=
  sample_exact I f n i h fit _ _ (fixed_exact I f R A n i bound abort last t mask c B ok)

variable (L : InstrumentReflection.Implementation (interpreter.circuit
   (R.protocol (ProtocolGrid.schedule I.wire f).copies.protocol) A n)) (sign : Bool) (positive : 1 ≤ n)

theorem root
    (last : coins → Transcript → Message → Run (Option (Bits (F.width n))) (memory A n) k s)
    (ok : ∀ a t c, Exact (Function.Embedding.refl _) (last a t c).plan s
      (TrialDilation.nativeTerminal I f C₀ R n i L sign positive a t c)) :
    Exact (Function.Embedding.refl _) (trial I f R A n i h bound fit none last t mask c).plan
      (length I f R n i s)
      (PrivateRootTrial.instrument I f C₀ R n i h L sign positive t mask c) :=
  exact I f R A n i h bound fit none last t mask c
    (TrialDilation.nativeTerminal I f C₀ R n i L sign positive) ok

theorem source (z : Fin (memory A n))
    (last : coins → Transcript → Message → Run (HeavyFreshTrial.Opened I f n) (memory A n) k s)
    (ok : ∀ a t c, Exact (Function.Embedding.refl _) (last a t c).plan s
      (HeavyFreshTrial.terminal I f C₀ R n i h L sign positive z a t c)) :
    Exact (Function.Embedding.refl _) (trial I f R A n i h bound fit none last t mask c).plan
      (length I f R n i s)
      (HeavyFreshTrial.fresh I f C₀ R n i h L sign positive z t mask c) :=
  exact I f R A n i h bound fit none last t mask c
    (HeavyFreshTrial.terminal I f C₀ R n i h L sign positive z) ok

end
end OwfCommit.RootCircuitTrial
