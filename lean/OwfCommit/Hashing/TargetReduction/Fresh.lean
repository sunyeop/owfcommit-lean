import OwfCommit.Hashing.TargetReduction.FreshBranch
import OwfCommit.Hashing.TargetReduction.FreshPick

/-! Uniform execution of the fresh stopped recorder with one dyadic stopping draw and compacted chronological output. -/
namespace OwfCommit.TargetReductionFresh

open StackProgramCode WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmRelease
open TargetReductionSchedule (Num)
open RecorderControllerCodec (cell)
open MeasuredProgramPlan (Plan)
open ResponseSamplerData (Serves)
open ResponseSamplerCompose (transform thenDo)
open ResponseSamplerLocal (constant)
open RootCircuitPlan (steps pick)
open TrialSubspace (Run)
open RootCircuitRead (singleCycle)
open WordAlgorithmFlush StackProgramUnary
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

open TargetReductionFreshCycle (Available)
open TargetReductionFreshBranch (save)
open RootCircuitRead (liveAll)
open RecorderControllerCodec (row)

variable {X : Type} {r k p w W b l z : X → ℕ} {u : X → Word}
    {E : X → Type} {enc : ∀ x, E x → Word}

theorem all (L : ∀ x, Run (E x) (2^(p x)) (k x) (l x))
    (R : ∀ x, E x → Run (Option (Bits (b x))) (2^(p x)) (k x) (z x))
    (power : ∀ x, 2^w x = W x) (fit : ∀ x, w x ≤ k x) (H : Fits r u)
    (P : Num r u p) (K : Num r u k) (B : Num r u b) (M : Num r u W) (T : Num r u l)
    (Z : Num r u z) (S : Serves r u (fun x => (L x).plan) l enc) (A : Available R r u enc) :
    Serves r u (fun x => (liveAll (power x) (fit x) (L x) (R x)).plan)
      (fun x => 1+(W x*(l x+z x)+l x)) (fun _ => save) := by
  have C := TargetReductionFreshCycle.serves L R K T S A
  have D := TargetReductionFreshPick.serves power H P K M
  apply thenDo (fun x j =>
      RootCircuitPlan.branch (singleCycle (L x) (R x)).plan (l x+z x) (L x).plan (l x)
        (Fin.cast (power x) j)) D K (number H 1)
  intro Y s v a h G _ _ data
  exact TargetReductionFreshBranch.serves
    (j := fun y => Fin.cast (power (a y)) ((pick (p (a y)) (k (a y)) (w (a y))).output (h y)))
    G.fit (G.get K) (G.get (plus H T Z)) (G.get T) data (G.get B) (G.get M)
    (C.pull G) (S.pull G)

theorem live {F : NativeTargetHash.Family} {n : X → ℕ}
    (L : ∀ x, Run (E x) (2^(p x)) (k x) (l x))
    (R : ∀ x, E x → Run (Option (Bits (F.width (n x)))) (2^(p x)) (k x) (z x))
    (power : ∀ x, 2^w x = W x) (fit : ∀ x, w x ≤ k x) (H : Fits r u)
    (P : Num r u p) (K : Num r u k) (B : Num r u (fun x => F.width (n x)))
    (M : Num r u W) (T : Num r u l) (Z : Num r u z)
    (S : Serves r u (fun x => (L x).plan) l enc) (A : Available R r u enc) :
    Serves r u (fun x => (RootCircuitRead.live (F := F) (n := n x)
      (power x) (fit x) (L x) (R x)).plan)
      (fun x => 1+(W x*(l x+z x)+l x)) (fun _ t => List.ofFn (row t)) := by
  apply transform (fun x => PreKeyInstrument.priorSlots (F := F) (n := n x) some)
    (all L R power fit H P K B M T Z S A)
  intro Y s v a t G D
  apply D.output
  intro i
  unfold save TargetReductionFreshOutput.encoded
  apply congrArg List.ofFn
  apply congrArg row
  funext j
  have identity {α : Type} (o : Option α) : o = o.bind some := by cases o <;> rfl
  exact identity _

end
end OwfCommit.TargetReductionFresh
