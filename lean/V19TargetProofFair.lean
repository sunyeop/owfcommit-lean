import V19TargetProofSchedule
import V19TargetProofTransport
import V19LengthProofField

/-! Sample an exactly uniform tape of any countable public width by allocating a metered polynomial cap and discarding only the unused independent bits. The result holds simultaneously for all observation widths. -/
namespace OwfCommit.V19TargetProofFair

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofPacket (cat)
open TwoPhaseCommitment (splitTape)
open V19PublicKey (Index)
open V19FairTapeMachine (Code WidthCode append)
open V19TargetProofSchedule (Num BitCode)
open V19LengthProofRead (initial observe)
open V19LengthProofField (extract average)
open V19PaddedFairTape (cap controller)
open V19PooledInverterSynthesis (Polynomial)
open V19PadProofInput (Transform Uniform pieces split_append)
open V19UniformInverter (backend)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {a b w : ℕ → ℕ}

def Counted (a : ℕ → ℕ) : Prop :=
  ∀ {X : Type} {r n : X → ℕ} {u : X → Word}, Fits r u → Num r u n →
    Num r u (fun x => a (n x))

theorem Counted.ofCode (A : WidthCode a) : Counted a :=
  fun h N => V19RoutineProofWidth.invoke A h N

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
    (V19RoutineProofWidth.invoke W h N) Y
  have U : BitCode r u (fun x => initial (le (n x)) (p x).2) :=
    (take h T (B h N)).output (fun _ => (extract _ _).symm)
  exact (cat h K U).output (fun _ => (V19FairTapeMachine.append_cells ..).symm)

theorem sample (ha : Polynomial a) (B : Counted b)
    (P : Code backend (fun n => a n + b n)) :
    ∃ Q : Code backend a, ∀ n m y, observe Q n m y =
      (PMF.uniformOfFintype (Bits (b n))).bind fun t => observe P n m (append y t) := by
  obtain ⟨c,k,bound⟩ := B.small
  let W := controller c k
  have w : Polynomial (cap c k) := V19PaddedFairTape.cap_poly c k
  have le : ∀ n, b n ≤ cap c k n := bound
  obtain ⟨R,run⟩ := V19TargetProofTransport.before
    (Poly.add (show Poly id a from ha) w) (trim_code a B W le) P
  refine ⟨.fair ha w W R,fun n m y => ?_⟩
  rw [observe,← average (le n)]
  apply congrArg (PMF.bind _)
  funext t
  rw [run,trim,split_append]

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F}
    (f : FunctionFamily d) (C : V19IndexedWireHash.Code I) (W : WidthCode d)

include C W in
theorem receiver : Counted (V19Grid.schedule I.wire f).copies.receiverCoins :=
  fun h N => V19TargetProofSchedule.receiver f C W h N

end
end OwfCommit.V19TargetProofFair
