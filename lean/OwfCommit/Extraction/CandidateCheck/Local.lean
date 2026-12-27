import OwfCommit.Recording.RepairOperations.Pull

/-!
A fresh recording slot receives a full basis measurement on a matching index. Only a
valid mismatch continues on the repaired state.
-/

namespace OwfCommit.CandidateCheck
open ClassicalInteraction Matrix MeasuredProgramPlan ResponseSamplerLocal
open RepairOperation
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false

open SourceStopExecution SourceStopExecution.Recorder
open private OwfCommit.GroupedRepair.select from OwfCommit.Recording.GroupedRepair
variable {X α : Type} [Fintype X] {d D k indices fingerprints : ℕ}
  (J : Instrument X d)
local notation "m" => localDim J
local notation "U" => (TrialDilation.forward J : Operator m)
local notation "Y" => Record indices fingerprints

def score (test : Option α → Bool) (answer : Fin d → Option α) : Operator d :=
  Matrix.diagonal (fun i => if test (answer i) then 1 else 0)

def LastExact (answer : Fin m → Option α) (encode : Operator D →ₗ[ℂ] Operator d)
    (P : Plan (Option α) D k) (t : ℕ) : Prop :=
  ∀ test : Option α → Bool, test none = false →
    encode (eval P t [] (fun q => if test q then 1 else 0)) =
      compress J (Uᴴ * score test answer * U)

def piece (read : Fin m → Y) (repair : Y → Instrument Bool m)
    (target : Fin indices → Bool) (answer : Fin m → Option α)
    (test : Option α → Bool) (B : Operator d) (z : Y) : Operator d :=
  match z with
  | none => 0
  | some (i,_) =>
    if target i then
      let V := OwfCommit.GroupedRepair.select read z * U
      compress J (Vᴴ * score test answer * V)
    else
      ∑ b, ∑ j,
        let K := (repair z).kraus b j * GroupedRepair.projector (TrialDilation.forward J) read z
        compress J (Kᴴ * (show Operator m from
          (localLayout J).extend (localLayout J) (if b then B else 0)) * K)

def FirstExact (read : Fin m → Y) (repair : Y → Instrument Bool m)
    (target : Fin indices → Bool) (answer : Fin m → Option α)
    (encode : Operator D →ₗ[ℂ] Operator d)
    (P : Plan (Bool × Option α) D k) (t : ℕ) : Prop :=
  ∀ (test : Option α → Bool), test none = false → ∀ B : Operator D,
    encode (eval P t [] (fun q => if q.1 then B else if test q.2 then 1 else 0)) =
      ∑ z, piece J read repair target answer test (encode B) z

end
end OwfCommit.CandidateCheck
