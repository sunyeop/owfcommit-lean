import OwfCommit.Recording.Roots.RootWireLaw
import OwfCommit.Binding.WireRows
import OwfCommit.Recording.Coverage.PlannedVisits

/-! Coupling the physical first-phase rows to the recursive reader on the
same source inputs and internal seeds. -/
namespace OwfCommit.FirstIdentification
open ThresholdParameters RecursiveTape RootWireLaw FirstPhaseRows RootReplay
open NativeHonestTree SharedHiding ClassicalInteraction
open scoped Classical
noncomputable section

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : ProtocolGrid.KeyWire F)
  (f : FunctionFamily d) {n : ℕ} (normal : output n 0 < n) (A : TreeThresholds (f n) (depth n))
private abbrev N := rootCount K f (n := n)
private abbrev hn : 0 < N K f (n := n) := Nat.zero_lt_succ _
abbrev bound := 1+7*ExchangeCost.nodeWidthBound n (N K f (n := n)) (d n)
abbrev schedule := PlannedVisits.rootSchedule A (N K f (n := n)) normal (bound K f (n := n)) (by unfold bound; omega)

def actual (s : SenderTape K f (n := n)) (w : Transcript) : Option (Bits (N K f (n := n))) :=
  if w.length = (ProtocolGrid.schedule K f).firstRounds n then nativeOutput K f (MembershipTape.nativeTape K f normal A s) w
  else none

def planned (s : SenderTape K f (n := n)) (w : Transcript) : Option (Bits (N K f (n := n))) :=
  firstRead (hn K f) (schedule K f normal A) (readChildren K f normal A s) (rootSeed K f normal A s) w

/-- Pointwise equality on concrete tapes discharges the entire first-phase
distributional premise, for all history-dependent receiver policies at once. -/
theorem completed (same : ∀ s w, actual K f normal A s w = planned K f normal A s w)
    {messages : Finset Message} (Q : ReplyPolicy messages) :
    Completed K f normal A Q ((schedule K f normal A).localRun Q) := by
  rintro ⟨w,i⟩
  rw [WireRows.first_mass, firstPublic_wireRow, compiled_first_row]
  apply congrArg
  let score := fun z : (Fin (N K f (n := n)) → RecursiveHiding.Tape A (N K f) normal (depth n)) ×
      Bits (phaseSpec (hn K f) A false).seedWidth =>
    if firstRead (hn K f) (schedule K f normal A) z.1 z.2 w.val = some i then (1 : ℝ) else 0
  refine Eq.trans (mean_congr _ _ (fun s => ?_))
    (FallbackMean.mean_uniform_map _ (children_seed_law K f normal A) score)
  change (if w.val.length = (ProtocolGrid.schedule K f).firstRounds n ∧
    nativeOutput K f (MembershipTape.nativeTape K f normal A s) w.val = some i then (1 : ℝ) else 0) =
      if planned K f normal A s w.val = some i then 1 else 0
  rw [← same, actual]
  by_cases eq : w.val.length = (ProtocolGrid.schedule K f).firstRounds n <;> simp [eq]

end
end OwfCommit.FirstIdentification
