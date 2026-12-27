import OwfCommit.Recording.RepairOperations.Coin
import OwfCommit.Recording.RepairOperations.Run

/-! A concrete plan for the active cyclic source. The stop index, slot
tape and seeds use single Hadamard words. The local estimate and repair
programs can share an encoding of the sender observable. -/
namespace OwfCommit.RepairOperation

open Matrix ClassicalInteraction MeasuredProgramPlan FiniteGateSet
open SourceStopExecution SourceStopExecution.Recorder SourceInstrument
open HeavyHistoryWorkspace RetainedWorkspace
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {T padded estimates seeds p k : ℕ}

def route {n w : ℕ} (h : 2^w = n) : Bits w ≃ Fin n :=
  (basis w).trans (finCongr h)

def tapeRoute (T : ℕ) {w : ℕ} (h : 2^w = padded) : Bits (T*w) ≃ (Fin T → Fin padded) where
  toFun x j := route h (fun i => x (finProdFinEquiv (j,i)))
  invFun f i := (route h).symm (f (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2
  left_inv x := by
    funext i
    simp only [Equiv.symm_apply_apply,Prod.mk.eta,Equiv.apply_symm_apply]
  right_inv f := by
    funext j
    simp only [Equiv.symm_apply_apply,Equiv.apply_symm_apply]

structure Build (T padded estimates seeds p k : ℕ) where
  positionBits : ℕ
  positionEq : 2^positionBits = T
  slotBits : ℕ
  slotEq : 2^slotBits = padded
  seedBits : ℕ
  seedEq : 2^seedBits = seeds
  estimate : Plan (Option (Fin estimates)) (2^p) k
  estimateTime : ℕ
  operation : Fin estimates → Fin padded → Fin seeds → Plan Bool (2^p) k
  operationTime : ℕ

variable (A : Build T padded estimates seeds p k)
def Build.script : Script T padded estimates seeds (2^p) k where
  steps :=
    {estimate := A.estimate
     estimateTime := A.estimateTime
     seed := coins p k (route A.seedEq)
     seedTime := 1
     operation := A.operation
     operationTime := A.operationTime}
  stop := coins p k (route A.positionEq)
  stopTime := 1
  tape := coins p k (tapeRoute T A.slotEq)
  tapeTime := 1

structure Build.Fits : Prop where
  stop : A.positionBits ≤ k
  tape : T*A.slotBits ≤ k
  seed : A.seedBits ≤ k
  estimate : Bounded A.estimate A.estimateTime
  operation : ∀ a c g, Bounded (A.operation a c g) A.operationTime

theorem Build.bounded (ok : A.Fits) : Bounded A.script.plan A.script.time :=
  A.script.bounded ⟨ok.estimate,coins_bounded _ ok.seed,ok.operation⟩
    (coins_bounded _ ok.stop) (coins_bounded _ ok.tape)

theorem Build.time : A.script.time =
    1 + (1 + (T * (A.estimateTime + (1 + A.operationTime)) + A.estimateTime)) := rfl

variable {X : Type} [Fintype X] {d : ℕ} {J : Instrument X d} {W r : ℕ} [NeZero W]
variable {sites indices fingerprints : ℕ} {Image : Type}
  {S : Operations sites padded (localDim J) estimates seeds indices fingerprints Image}
  {I : Instrument (Option (Fin estimates)) d}
  {encode : Operator (2^p) →ₗ[ℂ] Operator d}
  [Nonempty (Fin seeds)] [Nonempty (Fin T)] [Nonempty (Fin padded)]

theorem Build.correct (ok : A.Fits)
    (estimate : ∀ E, encode (eval A.estimate A.estimateTime [] E) = ipull I (fun y => encode (E y)))
    (operation : ∀ a c g E, encode (eval (A.operation a c g) A.operationTime [] E) =
      localPull J (S.read c g) (S.repair a c g) (fun b => encode (E b)))
    {used : ℕ} (fits : used+T-1 ≤ W)
    (E : Label T padded estimates seeds indices fingerprints → Operator (dim J W r))
    (F : Bool → Operator (2^p))
    (h : ∀ y, Restricts J W r (used+T-1) (E y) (encode (F y.2.2.2.isSome))) :
    Restricts J W r used (ipull (SourceInstrument.instrument (T := T)
      (RawSource.withoutHeavy (cyclic J W r S I)) true) E)
      (encode (eval A.script.plan A.script.time [] F)) :=
  A.script.correct (S := S) (I := I)
    ⟨estimate,coins_draw _ _ ok.seed,operation⟩
    (coins_draw _ _ ok.stop) (coins_draw _ _ ok.tape) fits E F h

end
end OwfCommit.RepairOperation
