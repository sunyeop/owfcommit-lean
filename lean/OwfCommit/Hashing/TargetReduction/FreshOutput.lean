import OwfCommit.Hashing.TargetReduction.FreshSteps
import OwfCommit.Hashing.TargetReduction.FreshRows

/-! Compute all completed trial results from disjoint history blocks, keeping only successful values in chronological order. -/
namespace OwfCommit.TargetReductionFreshOutput

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmBit
open GateArithmeticPacket (cat)
open WordAlgorithmPredicate (branch natLt)
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable
open HonestImplementationBits (width)
open TargetReductionSchedule (Num BitCode)
open RecorderControllerCodec (cell)
open FairTapeMachine (append append_cells)
open MeasuredProgramSpec (record)
open MeasuredProgramPlan (Plan)
open ResponseSamplerData (Serves Access Slots)
open ResponseSamplerCompose (transform thenDo)
open ResponseSamplerLocal (bind constant)
open RootCircuitPlan (steps stopped pick)
open TrialSubspace (Run)
open RootCircuitRead (singleCycle)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

open GateArithmeticTable (room index extended source)
open TargetReductionFreshSteps (recorded)
open TargetReductionFreshRows (keep compact records selected)
open RecorderInstrument (History)

variable {X : Type} {r k d c j b w : X → ℕ} {u : X → Word}
    {E : X → Type}
    {C : ∀ x, Plan (E x × Option (Bits (b x))) (d x) (k x)}
    {h : ∀ x, List (Bits (k x))}

theorem tableAccess (H : Fits r u) (J : Num r u j) :
    Access r u (source j r) (extended j u) (fun i : Range j => i.1) :=
  ⟨room H J,(self r).restrict _,WordAlgorithmPair.tail (room H J)⟩

theorem collect (L : ∀ x, Plan (E x) (d x) (k x)) (H : Fits r u)
    (K : Num r u k) (T : Num r u c) (J : Num r u j)
    (S : Serves r u C c (fun _ t => List.ofFn (cell t.2)))
    (D : Slots r u h) (full : ∀ x, j x*c x ≤ (h x).length) :
    Computes r u (fun x => compact (History.candidates (j x)
      (((steps (C x) (c x) (L x) (j x)).output (h x)).1))) := by
  let p := fun i : Range j => i.1
  let row := fun x => ((steps (C x) (c x) (L x) (j x)).output (h x)).1
  have G := tableAccess H J
  have I := index H J
  have period := G.get T
  let offset := fun i : Range j => i.2.val*c (p i)
  have lo (i : Range j) : offset i + c (p i) ≤ (h (p i)).length := by
    unfold offset
    rw [← Nat.succ_mul]
    exact (Nat.mul_le_mul_right _ i.2.isLt).trans (full _)
  have tail := ((D.pull G).split G.fit (G.get K) (times G.fit I period)
    (fun i => (Nat.le_add_right _ _).trans (lo i))).2
  have fit (i) : c (p i) ≤ ((h (p i)).drop (offset i)).length := by
    rw [List.length_drop]
    have le := lo i
    omega
  have block := (tail.split G.fit (G.get K) period fit).1
  have eq (i) : (((h (p i)).drop (offset i)).take (c (p i))).length = c (p i) :=
    (List.length_take).trans (min_eq_left (fit i))
  have data := S.output p _ G block eq
  have codes : Given r u j (fun x i => keep (History.record (j x) (row x) i).2) := by
    apply selected G.fit
    apply data.output
    intro i
    dsimp only [row]
    rw [recorded]
  exact (table H J codes).output (fun x => records (j x) (row x))

def encoded {k b : ℕ} {E : Type} (w : ℕ) (z : History E (Bits b) k) : Word :=
  List.ofFn (RecorderControllerCodec.row (fun i : Fin w => (History.candidates k z)[i.val]?))

theorem output (L : ∀ x, Plan (E x) (d x) (k x)) (H : Fits r u)
    (K : Num r u k) (T : Num r u c) (J : Num r u j) (B : Num r u b) (W : Num r u w)
    (S : Serves r u C c (fun _ t => List.ofFn (cell t.2)))
    (D : Slots r u h) (full : ∀ x, j x*c x ≤ (h x).length) (small : ∀ x, j x ≤ w x) :
    Computes r u (fun x => encoded (w x) (((steps (C x) (c x) (L x) (j x)).output (h x)).1)) :=
  TargetReductionFreshRows.pack H B W (collect L H K T J S D full)
    (fun x => (History.candidates_length_le _ _).trans (small x))

end
end OwfCommit.TargetReductionFreshOutput
