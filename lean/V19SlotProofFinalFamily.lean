import V19SlotProofFinalCalibrate

/-! Slot-local Kraus presentations. Each score, position and seed
may have a distinct physical representation of the same two channels.
The first and last measurements each use the corresponding local data. -/
namespace OwfCommit.V19SlotProofFinalFamily

open ClassicalInteraction Matrix V19MotionProof V19GaugeProof
open V19FlowProofPlan (eval)
open SourceStopExecution SourceStopExecution.Recorder
open V19FinishProof (Verified answer)
open V19SlotProofFinalController (Pair program)
open V19SlotProofFinalRead (slice)
open V19SlotProofReport (state)
open V19GaugeProof.Bank (Factors up label active slotRepair)
open V19HeavyWorkspaceSender (Layout)
open scoped Classical

noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false

variable {d r p k w l m z T i g sites : ℕ} {Image X : Type} [Fintype X]
    [Nonempty (Fin z)]
    {L : Layout d r}
    {K : Instrument X L.dim} {I : Instrument (Option (Fin l)) L.dim}
    (S : Operations sites m (localDim K) l z i g Image)
    (site : Fin sites) (witness : Fin (localDim K) → Bits w)
    (A : Build T m l z p k) (C : Pair i g p k w l m z)
    (e : Fin d ↪ Fin (2^p))
    (pick raw : Fin m → Fin z → Option X → Record i g)
    (pred : Fin l → Option (Fin l) → Bool)
    (out : Option X → Option (Bits w))

def Calibrated (L : Layout d r) (K : Instrument X L.dim)
    (I : Instrument (Option (Fin l)) L.dim)
    (C : Pair i g p k w l m z) (e : Fin d ↪ Fin (2^p))
    (pick raw : Fin m → Fin z → Option X → Record i g)
    (pred : Fin l → Option (Fin l) → Bool) (out : Option X → Option (Bits w)) : Prop :=
  ∀ y c s, ∃ (J : Instrument X d) (E : Instrument (Option (Fin l)) d),
    Factors L J K ∧ Factors L E I ∧
      ∃ (a : Fin (localDim J) ↪ Fin (2^p))
        (b : Fin (localDim (active J E)) ↪ Fin (2^p)) (old : Run (Record i g) (2^p) k 1),
      V19GaugeProof.Valid J (active J E) (label J (raw c s)) (pred y) e a b
        { (C.first y c s).plan with read := old } ∧
      Reads a (label J (pick c s)) (C.first y c s).plan.read ∧
      ∀ v, (C.first y c s).read (state (a v)) = label J out v

theorem verified (fit : A.Fits)
    (meter : ∀ B, ((up L).comp (slice e)) (eval A.estimate A.estimateTime [] B) =
      ipull I (fun y => ((up L).comp (slice e)) (B y)))
    (clock : A.operationTime = duration C.fuel)
    (used : ∀ y c s, A.operation y c s = (source (C.first y c s).plan C.fuel).plan)
    (sameRead : ∀ c s, S.read c s = label K (pick c s))
    (sameRepair : ∀ y c s, S.repair y c s = slotRepair K I (raw c s) (pred y) C.fuel)
    (sameAnswer : answer S site C.target witness = label K out)
    (endSlot : ∃ y c s, C.last = C.first y c s)
    (slots : Calibrated L K I C e pick raw pred out) :
    Verified K S I site C.target witness ((up L).comp (slice e)) (program A C) := by
  constructor
  · change V19MotionProof.Valid K S I _ A.script.steps
    constructor
    · exact meter
    · exact coins_draw _ _ fit.seed
    · intro y c s B
      obtain ⟨J,E,trial,estimate,a,b,o,h,read,_⟩ := slots y c s
      change up L ((eval (A.operation y c s) A.operationTime [] B).submatrix e e) = _
      rw [used,clock,sameRead,sameRepair]
      exact trial.local_exact_mixed estimate (pick c s) (raw c s) (pred y) C.fuel e _
        (V19SlotProofFinalMixed.normal J (active J E) _ _ _ e a b
          (C.first y c s).plan o C.fuel h read) B
  · intro y c s
    obtain ⟨J,E,trial,estimate,a,b,o,h,read,correct⟩ := slots y c s
    rw [sameRead,sameRepair,sameAnswer]
    exact trial.first_exact_mixed estimate (pick c s) (raw c s) (pred y) C.fuel C.target out (slice e) _
      (V19SlotProofFinalMixed.first J (active J E) _ _ _ e a b (C.first y c s).plan o C.target
        (label J out) C.fuel C.room (C.first y c s).read correct h read)
  · obtain ⟨y,c,s,endEq⟩ := endSlot
    obtain ⟨J,E,trial,_,a,b,o,h,_,correct⟩ := slots y c s
    rw [sameAnswer]
    change V19FinishProof.LastExact K _ _
      (V19SlotProofFinalScheme.finalRun (V19SlotProofFinalPhysical.whole p)
        (V19SlotProofFinalPhysical.sample C.last.read) C.last.plan C.room).plan 2
    rw [endEq]
    exact trial.last_exact out (slice e) _
      (V19SlotProofFinalMixed.last J (active J E) _ _ e a b (C.first y c s).plan o (label J out)
        C.room (C.first y c s).read correct h)

end
end OwfCommit.V19SlotProofFinalFamily
