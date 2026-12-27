import OwfCommit.Arguments.Implementation.Gap

/-! A bounded menu of first and terminal controllers suffices. The generated
sender uses its own fixed live gate and measurement tables for all lengths. -/
namespace OwfCommit.ArgumentImplementationTransfer
open Filter ArgumentReduction SharedOpeningProgram
open OpeningFramingHardware (Bounded finite_hardware)
open ArgumentImplementationGap (Start)
open ArgumentImplementationEmission (implementation)
open OpeningRequestBudget (requests_polynomial)
open HonestArgumentCost (Polynomial)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency false

variable {K : ReductionModel} {R : Relation} {d : ℕ → ℕ} {F : NativeTargetHash.Family}
  (D : WitnessPreservingReduction K R) (key : ProtocolGrid.KeyWire F) (f : FunctionFamily d)
local notation "U" => uniformFamily R
local notation "gen" => @uniformGenerators R
local notation "len" => @uniformGenerator_polynomial R
local notation "J" => SenderMachine.interpreter

def Ends : Prop := ∀ (A : Program R) t, ∃ cap loss : ℕ, ∀ᶠ n in atTop,
  ∃ B : Hardware, Bounded cap B ∧
    ∃ s : Start D key f A n B, s.Check D key f A n (inversePower n loss) (inversePower n (loss+t+1))

theorem transfer (keyWidth : Polynomial key.width) (hash : Polynomial F.input)
    (image : Polynomial d) (edges : Ends D key f) :
    OpeningAdvantage.FrequentlyTransfers D U gen len J key f := by
  intro A t large
  obtain ⟨cap,loss,compiled⟩ := edges A t
  let Index := {B : Hardware // Bounded cap B}
  let _ : Finite Index := finite_hardware cap
  have size := requests_polynomial D key f A keyWidth hash image
  choose inst install using fun i : Index => implementation A.toHardware i.val size
  let actual := fun i : Index => OpeningAdvantage.actualGap J key f (inst i)
  let stream := NPStreamReduction.expectedGap D U gen len key f A
  have pointwise : ∀ᶠ n in atTop, ∃ i, inversePower n loss * stream n ≤
      actual i n + inversePower n (loss+t+1) := by
    filter_upwards [compiled] with n ok
    obtain ⟨B,h,s,last⟩ := ok
    refine ⟨⟨B,h⟩,s.lower D key f A n (install ⟨B,h⟩) _ _ ?_ last⟩
    unfold inversePower
    positivity
  obtain ⟨i,gaps⟩ := OpeningFramingTransfer.select stream actual t loss large pointwise
  exact ⟨inst i,loss+t+1,gaps⟩

end
end OwfCommit.ArgumentImplementationTransfer
