import V19PathProof
import V19ScheduleProofSchedule

/-! Specialization to the scheduled verifier. The measured branch identity
comes from the native schedule law, including on entangled inputs. -/
namespace OwfCommit.V19PathProofNative

open ClassicalInteraction GuessCircuitCost KrausEquality
open V19AdaptiveVerifierProgram (Program)
open V19PathProofSpec (Realization)
open V19ScheduleProofControl (slot steps loaded_fits)
open V19ScheduleProofSchedule (schedule)
open V19RejectProofCode (Ready Core)
open V19RejectProofColumns (actual Accurate Correct)

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable (A : Program) (D : BitProtocol) (J : Round)

/-- Every loaded call fits its history slot, independently of the path. -/
theorem fits (x : Bits (V19DrawProofBits.width D J.n J.h)) (hist : List (Bits (slot A J)))
    (V : V19SharedOpening.Word J.d J.d) (ok : (schedule A D J x).word hist = some V) :
    V.env ≤ slot A J := by
  obtain ⟨H,phase,loaded⟩ := V19ScheduleProofSchedule.source A D J x hist ok
  exact loaded_fits A _ loaded

variable {W : V19PhysicalWorkspace.Program J.d}

theorem reference (valid : W.Preserves) (R : Realization W (schedule A D J) (steps D J))
    {r : ℕ} (ρ : JointOperator J.d r) :
    referenceAction (matchedKraus (W.circuit valid)) ρ = (actual A D J).branch true ρ :=
  (V19PathProof.reference valid R ρ).trans (V19ScheduleProofSchedule.matched A D J ρ).symm

theorem accurate (valid : W.Preserves) (R : Realization W (schedule A D J) (steps D J)) :
    Accurate (actual A D J) W valid ((1/2 : ℝ)^J.n) :=
  V19PathProof.accurate _ valid R (by positivity) (V19ScheduleProofSchedule.matched A D J)

theorem correct (C : Core A) (R : ∀ x : Ready A,
    Realization (C.output x) (schedule A D x.val) (steps D x.val)) :
    Correct D C :=
  fun x => accurate A D x.val (C.valid x) (R x)

end
end OwfCommit.V19PathProofNative
