import V19EndLiftProofSourceParent
import V19EndLiftProofSourceNative

/-! An original-sender trial uses the native parent program and post-mask
continuation. The intervening root stop has only the original sender as its
quantum input and output. The same prefix guard handles unreachable controls. -/
namespace OwfCommit.V19EndLiftProofSource
open Matrix ClassicalInteraction NativeSenderOpening ProverInstruments
open V19HeavyWorkspaceSender V19GaugeProof.Bank V19PublicKey V19MotionProof
open V19FlowProofPlan V19PropagateProof V19HeavyParentInstrument V19FreshProofDual
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 340000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false

open V19InstrumentReflection V19HeavyWorkspaceReflection
open V19HeavyPrefixWorkspace V19HeavyCommonWorkspace
open V19HeavyFreshTrial (Opened)
open SourceStopExecution
attribute [local irreducible] Preserves V19MotionProof.ipull V19Grid.schedule
  V19HeavyFreshTrial.fresh RecorderInstrument.Plan.liveStopped V19PropagateProof.pull
open private OwfCommit.V19HeavyPreparation.afterStop
  OwfCommit.V19HeavyPreparation.atMask from V19HeavyPreparation

section Any
variable {X Y : Type} [Fintype X] [Fintype Y] {d w : ℕ} (L : Layout d w)
    {J : Instrument X d} {K : Instrument X L.dim} {M : Instrument Y d} {N : Instrument Y L.dim}

theorem after (h : Factors L J K) (last : Factors L M N) :
    Factors L (OwfCommit.V19HeavyPreparation.afterStop J M)
      (OwfCommit.V19HeavyPreparation.afterStop K N) := by
  intro A
  unfold OwfCommit.V19HeavyPreparation.afterStop
  rw [ipull_readout,ipull_readout,ipull_keep,ipull_keep]
  exact (congrArg (ipull K) (funext fun _ => last A)).trans (h _)

end Any

attribute [local irreducible] Factors

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) {w : ℕ} (L : Layout C.memory w) (O : Layout C.output w)
  (z : Fin w) (n : ℕ) (normal : (V19Grid.schedule I.wire f).normal n = true)
  (U : Implementation C) (negate : Bool) (positive : 1 ≤ n)

local notation "A" => V19Grid.schedule I.wire f
local notation "R" => V19Abort.rule I.wire f
local notation "B" => circuit C L O z
local notation "U₊" => implementation C L O z U
local notation "Copy" => Fin ((A).copies.count n)

theorem same_tree (j : ℕ) : tree B A n R j = tree C A n R j := by
  have fixed_eq (tape : V19KeyInjection.Tape A n) (k : ℕ) :
      V19HeavyPrefixWorkspace.fixed B A n R tape k = V19HeavyPrefixWorkspace.fixed C A n R tape k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [V19HeavyPrefixWorkspace.fixed,V19HeavyPrefixWorkspace.fixed,ih]
      have sig : successors B A n R tape k = successors C A n R tape k := by
        funext p
        unfold successors
        apply congrArg (fun f => Finset.univ.biUnion f)
        funext o
        rw [show ((B).send k p.1 p.2).report o = (C.send k p.1 p.2).report o from rfl]
        cases (C.send k p.1 p.2).report o with
        | none => rfl
        | some pair => cases pair; rfl
      rw [sig]
  unfold tree
  exact congrArg (fun g => Finset.univ.biUnion g) (funext fun tape => fixed_eq tape j)

variable {Y : Type} [Fintype Y] (small : Fin C.memory)
    (T : Transcript → Message → C.Control → Instrument Y C.memory)
    (i : Fin ((V19Grid.schedule I.wire f).copies.count n))

def post (t : Transcript) (m : Message) (c : C.Control) : Instrument (Opened I f n) C.memory :=
  OwfCommit.V19HeavyPreparation.afterStop (T t m c)
    (V19HeavyFreshTrial.fresh I f C R n i normal U negate positive small t m c)

def native (t : Transcript) (c : C.Control) : Instrument (Opened I f n) C.memory :=
  let P := withTerminal (C := C) none (post I f C n normal U negate positive small T i)
    (atCopy I f C n normal i (some (t,c)))
  RecorderMarginals.readout P.instrument P.report

def trial (t : Transcript) (c : C.Control) : Instrument (Opened I f n) C.memory :=
  if (t,c) ∈ V19FiniteProofPadding.source n (tree C A n R (V19FreshParent.sourceCut I.wire f n normal i))
  then native I f C n normal U negate positive small T i t c
  else V19TrialDilation.halt none C.memory

variable {Ω E : Type} [Fintype Ω] [Fintype E]
  (factory : Fin ((V19Grid.schedule I.wire f).copies.count n) → Transcript → Message → C.Control →
    RecorderInstrument.Plan Ω E (Bits (F.width n)) L.dim)
  (large : Fin L.dim) (W : ℕ) [NeZero W]
  (D : Transcript → Message → C.Control →
    Instrument (RecorderInstrument.StoppedOutcome Ω E (Bits (F.width n)) W) C.memory)

theorem prepared (t : Transcript) (c : C.Control)
    (ok : ∀ s m q, Factors L (D s m q) ((factory i s m q).liveStopped W)) :
    Factors L (native I f C n normal U negate positive (L.coordinates large).1 D i t c)
      (V19HeavyPreparation.instrument I f B n normal factory positive U₊ negate large W i t c) := by
  have work : Preserves L (atCopy I f C n normal i (some (t,c)))
      (atCopy I f B n normal i (some (t,c))) :=
    parent C L O z R n (V19ParentJobCoins.jobs I.wire f n normal i)
      (V19FreshParent.sourceCut I.wire f n normal i) (V19PreKeyExecution.boundary A n i) (some (t,c))
  exact collapse L (withRead C L O z none
    (J := post I f C n normal U negate positive (L.coordinates large).1 D i)
    (K := OwfCommit.V19HeavyPreparation.atMask I f B n normal factory positive U₊ negate large W i)
    work (fun s m q =>
      after L (ok s m q) (fresh_factor I f C L O z R n i normal U negate positive large s m q)))

theorem shared (t : Transcript) (c : C.Control)
    (ok : ∀ s m q, Factors L (D s m q) ((factory i s m q).liveStopped W)) :
    Factors L (trial I f C n normal U negate positive (L.coordinates large).1 D i t c)
      (V19HeavySharedRecorder.instrument I f B n normal factory positive U₊ negate large W i t c) := by
  unfold V19HeavySharedRecorder.instrument atPrefix
  apply padded
  unfold V19HeavySharedRecorder.select trial
  by_cases e : (t,c) ∈ V19FiniteProofPadding.source n (tree C A n R (V19FreshParent.sourceCut I.wire f n normal i))
  · have fwd : (t,c) ∈ V19FiniteProofPadding.source n (tree B A n R (V19FreshParent.sourceCut I.wire f n normal i)) := by
      rw [same_tree I f C L O z n]
      exact e
    rw [dite_eq_left fwd,ite_eq_left e]
    exact prepared I f C L O z n normal U negate positive i factory large W D t c ok
  · have fwd : (t,c) ∉ V19FiniteProofPadding.source n (tree B A n R (V19FreshParent.sourceCut I.wire f n normal i)) := by
      rw [same_tree I f C L O z n]
      exact e
    rw [dite_eq_right fwd,ite_eq_right e]
    exact aborted L none

end
end OwfCommit.V19EndLiftProofSource
