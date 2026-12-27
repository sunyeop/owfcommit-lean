import OwfCommit.Binding.Reduction.SenderCollision
import OwfCommit.Circuits.Realization.PhysicalReadout

/-! Weight the supplied physical dilation's measured collision outcome by
the original stopped sender run. The target is fixed before the key. -/
namespace OwfCommit.SenderPhysicalCollision

open NativeSenderOpening OpeningReadout SenderCollision CompilerTarget Matrix
open scoped Classical ENNReal ComplexOrder
noncomputable section

structure RowDilation (test : OpeningTest) (negate : Bool) where
  gates : PhysicalReadout.Dilation test.dim
  compression : gates.initᴴ * gates.accept * gates.init = OpeningHybrid.effect test negate

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d)
  (R : PublicStop.Rule) (C : Circuit) (n : ℕ)

private abbrev A := ProtocolGrid.schedule K f
private abbrev P := stopped (A K f) R
private abbrev actualRun := run C (P K f R) n (R.valid n)
private abbrev actualIndex := index C (P K f R) n (R.valid n)

variable (i : Fin ((A K f).copies.count n)) (negate : Bool) (target : Bits (F.width n))

/-- Gates are needed only at supported terminal positions whose selected copy
parses as branch one and whose digest matches the fixed target. -/
abbrev Dilations :=
  (p : Terminal (A K f) R C n) → some p ∈ (actualRun K f R C n).support →
    (D : Row (A K f) R n i (localTest C (P K f R) n p)) → parse (A K f) R C n i p = some D →
    F.targetHashGame.hash n D.decodedKey target = D.head.hash →
    RowDilation (localTest C (P K f R) n p) negate

variable (G : Dilations K f R C n i negate target) (positive : 1 ≤ n)

def success : (actualRun K f R C n).support → ℝ
  | ⟨none,_⟩ => 0
  | ⟨some p,supported⟩ => match parsed : parse (A K f) R C n i p with
    | none => 0
    | some D =>
      if matching : F.targetHashGame.hash n D.decodedKey target = D.head.hash then
        PhysicalReadout.measuredCollision D (G p supported D parsed matching).gates positive target
      else 0

theorem success_matched (p : Terminal (A K f) R C n)
    (supported : some p ∈ (actualRun K f R C n).support)
    (D : Row (A K f) R n i (localTest C (P K f R) n p))
    (parsed : parse (A K f) R C n i p = some D)
    (matching : F.targetHashGame.hash n D.decodedKey target = D.head.hash) :
    success K f R C n i negate target G positive ⟨some p,supported⟩ =
      PhysicalReadout.measuredCollision D (G p supported D parsed matching).gates positive target := by
  simp only [success]
  split
  · rename_i missing
    rw [parsed] at missing
    contradiction
  · rename_i D' other
    have eq : D' = D := Option.some.inj (other.symm.trans parsed)
    subst D'
    rw [dite_eq_left matching]

theorem success_nonneg (o : (actualRun K f R C n).support) :
    0 ≤ success K f R C n i negate target G positive o := by
  rcases o with ⟨_ | p,supported⟩
  · exact le_rfl
  · simp only [success]
    split
    · exact le_rfl
    · split
      · exact PhysicalReadout.measuredCollision_nonneg ..
      · exact le_rfl

/-- The physical collision contribution keeps the original terminal PMF
weights. Abort, branch two, and digest mismatches contribute zero. -/
def measuredMass : ℝ :=
  ∑ j, ProverResponseLaw.prefixWeight (actualRun K f R C n) (actualIndex K f R C n) j *
    success K f R C n i negate target G positive (actualIndex K f R C n j)

theorem squared_selected_gap_le_measured_collision :
    4*(selectedGap R C n K f i positive negate target)^2 ≤
      selectedVerifiedMass R C n K f i positive negate target * measuredMass K f R C n i negate target G positive := by
  unfold measuredMass
  apply squared_selected_gap_le_success R C n K f i positive negate target
    (success K f R C n i negate target G positive) (success_nonneg K f R C n i negate target G positive)
  intro p supported D parsed matching
  dsimp only
  rw [success_matched K f R C n i negate target G positive p supported D parsed matching]
  let row := G p supported D parsed matching
  exact PhysicalReadout.squared_gap_le_measured_collision D row.gates negate positive target
    row.compression matching

end
end OwfCommit.SenderPhysicalCollision
