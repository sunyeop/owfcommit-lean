import OwfCommit.Recording.TrialWires.FinalController
import OwfCommit.Recording.TrialSubspace.Finish
import OwfCommit.Extraction.CandidateCheck.Last

/-! Both public measurements and the intervening ordinary steps use
the same source trial and estimator. The retained spectator is lifted
only after proving the local measurement identities. -/
namespace OwfCommit.TrialWireFinalVerified

open ClassicalInteraction Matrix RepairOperation TrialSubspace
open MeasuredProgramPlan (eval)
open SourceStopExecution SourceStopExecution.Recorder
open CandidateCheck (Verified answer)
open TrialWireFinalController (Pair Terminal program)
open TrialWireFinalRead (slice)
open TrialWireReport (state)
open TrialWireFinalPhysical (first last)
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
    (pick : Fin m → Fin z → Option X → Record i g)
    (pred : Fin l → Option (Fin l) → Bool)
    (out : Option X → Option (Bits w))

theorem calibrated (trial : Factors L J K) (estimate : Factors L E I)
    (fit : A.Fits) (meter : Exact e A.estimate A.estimateTime E)
    (clock : A.operationTime = duration C.fuel)
    (used : ∀ y c s, A.operation y c s = (source (C.first y c s).plan C.fuel).plan)
    (sameRead : ∀ c s, S.read c s = label K (pick c s))
    (sameRepair : ∀ y c s, S.repair y c s = slotRepair K I (pick c s) (pred y) C.fuel)
    (sameAnswer : answer S site C.target witness = label K out)
    (endSlot : ∃ y c s, C.last = C.first y c s)
    (slots : ∀ y c s, ∃ (a : Fin (localDim J) ↪ Fin (2^p))
        (b : Fin (localDim (active J E)) ↪ Fin (2^p)),
      TrialSubspace.Valid J (active J E) (label J (pick c s)) (pred y) e a b (C.first y c s).plan ∧
      ∀ v, (C.first y c s).read (state (a v)) = label J out v) :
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
      obtain ⟨a,b,h,_⟩ := slots y c s
      change up L ((eval (A.operation y c s) A.operationTime [] B).submatrix e e) = _
      rw [used,clock,sameRead,sameRepair]
      exact trial.local_exact estimate (pick c s) (pred y) C.fuel e _
        (source_exact J (active J E) _ _ e a b (C.first y c s).plan h C.fuel) B
  · intro y c s
    obtain ⟨a,b,h,correct⟩ := slots y c s
    rw [sameRead,sameRepair,sameAnswer]
    exact trial.first_exact estimate (pick c s) (pred y) C.fuel C.target out (slice e) _
      (first J (active J E) _ _ e a b (C.first y c s).plan C.target
        (label J out) C.fuel C.room (C.first y c s).read correct h)
  · obtain ⟨y,c,s,endEq⟩ := endSlot
    obtain ⟨a,b,h,correct⟩ := slots y c s
    rw [sameAnswer]
    change CandidateCheck.LastExact K _ _
      (TrialWireFinalScheme.finalRun (TrialWireFinalPhysical.whole p)
        (TrialWireFinalPhysical.sample C.last.read) C.last.plan C.room).plan 2
    rw [endEq]
    exact trial.last_exact out (slice e) _
      (last J (active J E) _ _ e a b (C.first y c s).plan (label J out)
        C.room (C.first y c s).read correct h)

end
end OwfCommit.TrialWireFinalVerified
