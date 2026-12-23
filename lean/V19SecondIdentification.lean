import V19ConditionalRow
import V19Pooling

/-! Every measured second-phase row of the selected sender is realized
by its parsed opening and the canonical postorder child execution. -/
namespace OwfCommit.V19SecondIdentification
open ClassicalInteraction V19Parameters V19EarlyDisclosure V19PrefixHiding NativePhaseHiding V19CompletedRows
open scoped Classical
noncomputable section

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : V19Grid.KeyWire F) (f : FunctionFamily d)
  {n : ℕ} (h : output n 0 < n) (A : TreeThresholds (f n) (depth n))
  {messages : Finset Message} (Q : ReplyPolicy messages)
private abbrev tag := V19MeasuredSuffix.publicTag K f (n := n) (messages := messages)
private abbrev Group := ↥(groups K f h A Q (tag K f))
private abbrev weight := measuredWeight Q (S K f) (T K f h A) (groupOf K f h A Q (tag K f))
private abbrev Row := ↥(SecondViews (S K f) (T K f h A) Q) × Bits (N K f (n := n))

def parsed (t : Group K f h A Q) (pos : 0 < weight K f h A Q t) : V19ParsedOpening.ParsedAt Q K f h A t.val.1 :=
  Classical.choice (V19ParsedOpening.group_parsed Q K f h A (tag K f) t pos)

theorem completed (t : Group K f h A Q) (O : V19ParsedOpening.ParsedAt Q K f h A t.val.1)
    (z : Row K f h A Q) :
    mass K f h A Q (tag K f) t.val z.1.val (some z.2) =
      weight K f h A Q t * Local.physicalLaw Q (S K f) (T K f h A) A t.val.1
        ((V19SecondPlan.toOpenedAt K f h A Q O).localRun K f h A Q) z := by
  let P := V19SecondPlan.ofParsed K f h A Q O
  let opened := V19SecondPlan.toOpenedAt K f h A Q O
  by_cases ext : t.val.1 <+: z.1.val
  · obtain ⟨w,view⟩ := ext
    have law := V19SecondRootLaw.physicalLaw_compiled A Q P (S K f) (T K f h A) t.val.1 w
      (V19SelectedOpening.membership K f h A t.val.1) O.positive (opened.selected K f h A Q) z view.symm
    change _ = _ * Local.physicalLaw Q (S K f) (T K f h A) A t.val.1 (opened.localRun K f h A Q) z
    rw [show Local.physicalLaw Q (S K f) (T K f h A) A t.val.1 (opened.localRun K f h A Q) z = _ from law,← view,← mul_assoc]
    apply V19Pooling.mass_pool K f h A Q t w z.2
    intro p hp σ pad₁ a same valid
    exact V19ConditionalRow.of_disclosure Q K f h A O p hp σ pad₁ a same valid w z.2
  · rw [V19SecondRootLaw.physicalLaw_outside A Q (S K f) (T K f h A) t.val.1 _ z ext,mul_zero]
    have group : t.val = (t.val.1,()) := Prod.ext rfl (Subsingleton.elim _ _)
    rw [group]
    apply V19Pooling.mass_off_prefix K f h A Q t.val.1 z.1.val (some z.2)
    rintro ⟨w,view⟩
    exact ext ⟨w,view.symm⟩

def replay : Replay K f h A Q where
  Label := Unit
  tag := tag K f
  opening t pos := V19SecondPlan.toOpenedAt K f h A Q (parsed K f h A Q t pos)
  completed t pos z := completed K f h A Q t (parsed K f h A Q t pos) z

end
end OwfCommit.V19SecondIdentification
