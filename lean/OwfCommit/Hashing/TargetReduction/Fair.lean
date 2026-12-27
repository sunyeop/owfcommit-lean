import OwfCommit.Hashing.TargetReduction.Schedule
import OwfCommit.Hashing.TargetReduction.Transport
import OwfCommit.Hashing.LengthPreserving.Field

/-! Sample an exactly uniform tape of any countable public width by allocating a metered polynomial cap and discarding only the unused independent bits. The result holds simultaneously for all observation widths. -/
namespace OwfCommit.TargetReductionFair

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticPacket (cat)
open TwoPhaseCommitment (splitTape)
open PublicHashKey (Index)
open FairTapeMachine (Code WidthCode append)
open TargetReductionSchedule (Num BitCode)
open LengthPreservingHashRead (initial observe)
open LengthPreservingHashField (extract average)
open PaddedFairTape (cap controller)
open PooledInverterSynthesis (Polynomial)
open NormalizationInput (Transform Uniform pieces split_append)
open UniformInverter (backend)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {a b w : ℕ → ℕ}

def Counted (a : ℕ → ℕ) : Prop :=
  ∀ {X : Type} {r n : X → ℕ} {u : X → Word}, Fits r u → Num r u n →
    Num r u (fun x => a (n x))

theorem Counted.ofCode (A : WidthCode a) : Counted a :=
  fun h N => WordAlgorithmWidth.invoke A h N

theorem Counted.small (A : Counted a) : Polynomial a := by
  have h : Fits (id : ℕ → ℕ) (digits id) := by
    apply (self id).mono
    intro x
    simp [digits,ones]
  exact size h (A h (identity _ _))

theorem Counted.add (A : Counted a) (B : Counted b) : Counted (fun n => a n+b n) :=
  fun h N => plus h (A h N) (B h N)

theorem Counted.mul (A : Counted a) (B : Counted b) : Counted (fun n => a n*b n) :=
  fun h N => times h (A h N) (B h N)

def trim (a : ℕ → ℕ) (le : ∀ n, b n ≤ w n) :
    Transform (fun n => a n+w n) (fun n => a n+b n) := fun n t =>
  let p := splitTape (a n) (w n) t
  append p.1 (initial (le n) p.2)

theorem trim_code (a : ℕ → ℕ) (B : Counted b) (W : WidthCode w) (le : ∀ n, b n ≤ w n) :
    Uniform (trim a le) := by
  intro X r n u y h N Y
  let p := fun x => splitTape (a (n x)) (w (n x)) (y x)
  obtain ⟨K,T⟩ := pieces (a := fun x => a (n x)) (v := y) h
    (WordAlgorithmWidth.invoke W h N) Y
  have U : BitCode r u (fun x => initial (le (n x)) (p x).2) :=
    (take h T (B h N)).output (fun _ => (extract _ _).symm)
  exact (cat h K U).output (fun _ => (FairTapeMachine.append_cells ..).symm)

theorem sample (ha : Polynomial a) (B : Counted b)
    (P : Code backend (fun n => a n + b n)) :
    ∃ Q : Code backend a, ∀ n m y, observe Q n m y =
      (PMF.uniformOfFintype (Bits (b n))).bind fun t => observe P n m (append y t) := by
  obtain ⟨c,k,bound⟩ := B.small
  let W := controller c k
  have w : Polynomial (cap c k) := PaddedFairTape.cap_poly c k
  have le : ∀ n, b n ≤ cap c k n := bound
  obtain ⟨R,run⟩ := TargetReductionTransport.before
    (Poly.add (show Poly id a from ha) w) (trim_code a B W le) P
  refine ⟨.fair ha w W R,fun n m y => ?_⟩
  rw [observe,← average (le n)]
  apply congrArg (PMF.bind _)
  funext t
  rw [run,trim,split_append]

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F}
    (f : FunctionFamily d) (C : IndexedWireHash.Code I) (W : WidthCode d)

include C W in
theorem receiver : Counted (ProtocolGrid.schedule I.wire f).copies.receiverCoins :=
  fun h N => TargetReductionSchedule.receiver f C W h N

end
end OwfCommit.TargetReductionFair
