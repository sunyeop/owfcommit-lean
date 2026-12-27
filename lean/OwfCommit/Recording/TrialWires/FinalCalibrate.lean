import OwfCommit.Recording.TrialWires.FinalMixed
import OwfCommit.Arguments.OpeningDevices.Mixed

/-! Assemble the retained source with the checked read and the original
repair on the same trial. The two diagonal label maps need not agree. -/
namespace OwfCommit.TrialWireFinalCalibrate

open ClassicalInteraction Matrix RepairOperation TrialSubspace
open MeasuredProgramPlan (eval)
open SourceStopExecution SourceStopExecution.Recorder
open CandidateCheck (Verified answer)
open TrialWireFinalController (Pair program)
open TrialWireFinalRead (slice)
open TrialWireReport (state)
open TrialSubspace.Bank (Factors up label active slotRepair)
open HeavyWorkspaceSender (Layout)
open scoped Classical

noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false

variable {d r p k w l m z T i g sites : ℕ} {Image X : Type} [Fintype X]
    [Nonempty (Fin z)]
    {L : Layout d r}
    {J : Instrument X d} {K : Instrument X L.dim}
    {E : Instrument (Option (Fin l)) d} {I : Instrument (Option (Fin l)) L.dim}
    (S : Operations sites m (localDim K) l z i g Image)
    (site : Fin sites) (witness : Fin (localDim K) → Bits w)
    (A : Build T m l z p k) (C : Pair i g p k w l m z)
    (e : Fin d ↪ Fin (2^p))
    (pick raw : Fin m → Fin z → Option X → Record i g)
    (pred : Fin l → Option (Fin l) → Bool)
    (out : Option X → Option (Bits w))

def Calibrated (J : Instrument X d) (E : Instrument (Option (Fin l)) d)
    (C : Pair i g p k w l m z) (e : Fin d ↪ Fin (2^p))
    (pick raw : Fin m → Fin z → Option X → Record i g)
    (pred : Fin l → Option (Fin l) → Bool) (out : Option X → Option (Bits w)) : Prop :=
  ∀ y c s, ∃ (a : Fin (localDim J) ↪ Fin (2^p))
      (b : Fin (localDim (active J E)) ↪ Fin (2^p)) (old : Run (Record i g) (2^p) k 1),
    TrialSubspace.Valid J (active J E) (label J (raw c s)) (pred y) e a b
      { (C.first y c s).plan with read := old } ∧
    Reads a (label J (pick c s)) (C.first y c s).plan.read ∧
    ∀ v, (C.first y c s).read (state (a v)) = label J out v

theorem verified (trial : Factors L J K) (estimate : Factors L E I)
    (fit : A.Fits) (meter : Exact e A.estimate A.estimateTime E)
    (clock : A.operationTime = duration C.fuel)
    (used : ∀ y c s, A.operation y c s = (source (C.first y c s).plan C.fuel).plan)
    (sameRead : ∀ c s, S.read c s = label K (pick c s))
    (sameRepair : ∀ y c s, S.repair y c s = slotRepair K I (raw c s) (pred y) C.fuel)
    (sameAnswer : answer S site C.target witness = label K out)
    (endSlot : ∃ y c s, C.last = C.first y c s)
    (slots : Calibrated J E C e pick raw pred out) :
    Verified K S I site C.target witness ((up L).comp (slice e)) (program A C) := by
  constructor
  · change RepairOperation.Valid K S I _ A.script.steps
    constructor
    · intro B
      change up L ((eval A.estimate A.estimateTime [] B).submatrix e e) = _
      rw [meter]
      exact (estimate (fun y => (B y).submatrix e e)).symm
    · exact coins_draw _ _ fit.seed
    · intro y c s B
      obtain ⟨a,b,o,h,read,_⟩ := slots y c s
      change up L ((eval (A.operation y c s) A.operationTime [] B).submatrix e e) = _
      rw [used,clock,sameRead,sameRepair]
      exact trial.local_exact_mixed estimate (pick c s) (raw c s) (pred y) C.fuel e _
        (TrialWireFinalMixed.normal J (active J E) _ _ _ e a b
          (C.first y c s).plan o C.fuel h read) B
  · intro y c s
    obtain ⟨a,b,o,h,read,correct⟩ := slots y c s
    rw [sameRead,sameRepair,sameAnswer]
    exact trial.first_exact_mixed estimate (pick c s) (raw c s) (pred y) C.fuel C.target out (slice e) _
      (TrialWireFinalMixed.first J (active J E) _ _ _ e a b (C.first y c s).plan o C.target
        (label J out) C.fuel C.room (C.first y c s).read correct h read)
  · obtain ⟨y,c,s,endEq⟩ := endSlot
    obtain ⟨a,b,o,h,_,correct⟩ := slots y c s
    rw [sameAnswer]
    change CandidateCheck.LastExact K _ _
      (TrialWireFinalScheme.finalRun (TrialWireFinalPhysical.whole p)
        (TrialWireFinalPhysical.sample C.last.read) C.last.plan C.room).plan 2
    rw [endEq]
    exact trial.last_exact out (slice e) _
      (TrialWireFinalMixed.last J (active J E) _ _ e a b (C.first y c s).plan o (label J out)
        C.room (C.first y c s).read correct h)

end
end OwfCommit.TrialWireFinalCalibrate
