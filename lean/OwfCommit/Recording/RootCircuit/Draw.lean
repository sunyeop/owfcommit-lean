import OwfCommit.Recording.RootCircuit.Post
import OwfCommit.Recording.RootCircuit.Plan
import OwfCommit.Recording.GuessCircuit.Mix
import OwfCommit.Extraction.ReceiverCoins.Row

/-! Exact physical sampling for the independent receiver choices. -/
namespace OwfCommit.RootCircuitDraw

open ClassicalInteraction NativeSenderOpening FiniteGateSet
open MeasuredProgramPlan (Plan eval)
open ResponseSamplerLocal (bind bounded_bind eval_bind)
open RepairOperation (Exact ipull ipull_then ipull_sample)
open TrialSubspace (Run)
open RootCircuitPlan (pick pick_bounded pick_eval)
open InstrumentComposition (mix)
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency false

variable {X Y : Type} [Fintype X] [Fintype Y] {p k w t : ℕ}

def draw (fit : w ≤ k) (decode : Bits w → X) (Q : X → Run Y (2^p) k t) :
    Run Y (2^p) k (1+t) :=
  ⟨bind (pick p k w) 1 (fun i => (Q (decode ((basis w).symm i))).plan),
    bounded_bind _ _ _ (pick_bounded fit) (fun i => (Q (decode ((basis w).symm i))).bound)⟩

theorem exact (fit : w ≤ k) (decode : Bits w → X) (Q : X → Run Y (2^p) k t)
    (μ : PMF X) (law : (PMF.uniformOfFintype (Bits w)).map decode = μ)
    (J : X → Instrument Y (2^p))
    (ok : ∀ x, Exact (Function.Embedding.refl _) (Q x).plan t (J x)) :
    Exact (Function.Embedding.refl _) (draw fit decode Q).plan (1+t) (mix μ J) := by
  intro E
  have eq (x : X) : eval (Q x).plan t [] E = ipull (J x) E := ok x E
  change eval (draw fit decode Q).plan (1+t) [] E = ipull (mix μ J) E
  simp only [draw,eval_bind,pick_eval fit,eq,mix,ipull_then,ipull_sample]
  rw [← (basis w).sum_comp]
  simp only [Equiv.symm_apply_apply,← Finset.smul_sum,Nat.cast_pow,Nat.cast_ofNat]
  rw [← law]
  exact GuessCircuitMix.uniform decode (fun x => ipull (J x) E)

open PublicHashKey ResampledTrial KeyInjection
open SourceCoinsRow (unpack)

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (n : ℕ) (i : Fin ((ProtocolGrid.schedule I.wire f).copies.count n))
  (h : (ProtocolGrid.schedule I.wire f).normal n = true)

local notation "S" => ProtocolGrid.schedule I.wire f

abbrev rows := ((S).copies.count n - (i.val+1)) * (S).copies.receiverWidth n

abbrev tree := (S).treeReceiver n - ResampledTrial.width I f n i h

structure Fits (k : ℕ) : Prop where
  key : I.wire.width n ≤ k
  second : tree I f n i h ≤ k
  later : rows I f n i ≤ k

variable (fit : Fits I f n i h k) (Q : Tape (ProtocolGrid.schedule I.wire f) n → Run Y (2^p) k t)
  (J : Tape (ProtocolGrid.schedule I.wire f) n → Instrument Y (2^p))

def sample : Run Y (2^p) k (1+(1+(1+t))) :=
  draw fit.key (I.wire.read n) fun key =>
    draw fit.second id fun second =>
      draw fit.later (unpack i ((S).copies.receiverWidth n)) fun later =>
        Q (keyTape I f n i h key second later)

def target : Instrument Y (2^p) :=
  letI : Fintype (Index.Keys F n) := I.finiteKeys n
  mix (Index.keys F n) fun key =>
    mix (PMF.uniformOfFintype (SecondTape I f n i h)) fun second =>
      mix (PMF.uniformOfFintype (LaterTape I f n i)) fun later =>
        J (keyTape I f n i h key second later)

theorem sample_exact (ok : ∀ a, Exact (Function.Embedding.refl _) (Q a).plan t (J a)) :
    Exact (Function.Embedding.refl _) (sample I f n i h fit Q).plan (1+(1+(1+t)))
      (target I f n i h J) := by
  let _ : Fintype (Index.Keys F n) := I.finiteKeys n
  unfold sample target
  refine exact fit.key (I.wire.read n) _ _ (I.wire.law n) _ ?_
  intro key
  refine exact fit.second id _ _ (PMF.map_id _) _ ?_
  intro second
  refine exact fit.later (unpack i ((S).copies.receiverWidth n)) _ _
    (PermutationDecoder.map_uniform _) _ ?_
  intro later
  exact ok _

end
end OwfCommit.RootCircuitDraw
