import OwfCommit.Hashing.TargetReduction.Pairing
import OwfCommit.Recording.RootCircuit.Read

/-! A recorder cycle exposes only its measured candidate. The classical controller passes the internal estimate to the repair routine. -/
namespace OwfCommit.TargetReductionFreshCycle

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

variable {X : Type} {r b d k l z : X → ℕ} {u : X → Word}
    {E : X → Type} {enc : ∀ x, E x → Word}
    (L : ∀ x, Run (E x) (d x) (k x) (l x))
    (R : ∀ x, E x → Run (Option (Bits (b x))) (d x) (k x) (z x))

def Available (r : X → ℕ) (u : X → Word) (enc : ∀ x, E x → Word) : Prop :=
  ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (a : Y → X) (y : ∀ i, E (a i)),
    Access r u s v a → Computes s v (fun i => enc (a i) (y i)) →
      Serves s v (fun i => (R (a i) (y i)).plan) (fun i => z (a i))
        (fun _ t => List.ofFn (cell t))

theorem serves (K : Num r u k) (T : Num r u l)
    (S : Serves r u (fun x => (L x).plan) l enc) (A : Available R r u enc) :
    Serves r u (fun x => (singleCycle (L x) (R x)).plan)
      (fun x => l x + z x) (fun _ t => List.ofFn (cell t.2)) := by
  apply thenDo (fun x y => ResponseSamplerLocal.map (R x y).plan (fun t => (y,t))) S K T
  intro Y s v a h G _ _ data
  let y := fun i => (L (a i)).plan.output (h i)
  apply transform (fun i t => (y i,t)) (A a y G data)
  intro Z q w p t H codes
  exact codes

end
end OwfCommit.TargetReductionFreshCycle
