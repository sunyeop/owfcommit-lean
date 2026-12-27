import OwfCommit.Binding.ResidualPrior
import OwfCommit.Binding.SecondPhase.SecondRootLaw
import OwfCommit.Binding.MeasuredSuffix
import OwfCommit.Binding.DisclosureOpened

/-! The residual tape law at one disclosure gives the recursive completed
row whenever the native readout agrees on the support of that law. -/
namespace OwfCommit.ConditionalRow
open NativeHonestTree ClassicalInteraction TwoPhaseCommitment ThresholdParameters
open NativeDisclosures ResidualPrior OpenedRecursion EarlyDisclosure
open scoped Classical BigOperators ENNReal
noncomputable section

variable {n d input : ℕ} {f : Bits n → Bits d} (A : TreeThresholds f (depth n)) (normal : output n 0 < n)
  {messages : Finset Message} (Q : ReplyPolicy messages)
private abbrev positive : 0 < input+1 := Nat.zero_lt_succ _
private abbrev R := RootTape A (input+1) normal (positive (input := input))

theorem sum_read (P : RootSchedule A normal input) (wire : Transcript) (i : Bits (input+1)) :
    (∑ z : R A normal (input := input),
      rootPrior A (input+1) normal Q positive (fun j => (P.children j).opening) z *
        (if SecondRootLaw.secondRead A P z.1 z.2 wire = some i then (1 : ℝ) else 0)) =
      SecondRootLaw.completedMass A Q P wire i := by
  rw [Fintype.sum_prod_type]
  unfold SecondRootLaw.completedMass
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro seed _
  by_cases eq : SecondRootLaw.secondRead A P x seed wire = some i <;>
    simp [rootPrior,SecondRootLaw.openedTape,eq,div_eq_mul_inv]
  exact Or.inl rfl

section Selected

variable {D : ℕ → ℕ} {F : NativeTargetHash.Family} (K : ProtocolGrid.KeyWire F) (family : FunctionFamily D)
  {m : ℕ} (h : output m 0 < m) (B : TreeThresholds (family m) (depth m))
private abbrev shape := selectedShape K family h B
private abbrev count := N K family (n := m)
private abbrev nz : 0 < count K family (m := m) := Nat.zero_lt_succ _
private abbrev eqv := rootEquiv B (count K family (m := m)) h (nz K family (m := m))
private abbrev assembled := assemble (d := D m) (sourceCode (D := D) (n := m)) (shape K family h B)

theorem residual_eq {ctx : Transcript} (O : ParsedOpening.ParsedAt Q K family h B ctx)
    (p : Disclosure (D m) (shape K family h B)) (w : Transcript) (i : Bits (count K family (m := m)))
    (law : ∀ x, (residualLaw (family m) _ p x).toReal =
      rootPrior B (count K family (m := m)) h Q (nz K family) O.children (eqv K family h B x))
    (reads : ∀ x ∈ (residualLaw (family m) _ p).support,
      ((w.length = (ProtocolGrid.schedule K family).secondRounds m ∧
        MeasuredSuffix.readAt K family h B ctx w (assembled K family h B p x) = some i) ↔
      SecondRootLaw.secondRead B (SecondPlan.ofParsed K family h B Q O) (eqv K family h B x).1 (eqv K family h B x).2 w = some i)) :
    (∑ x, (residualLaw (family m) _ p x).toReal *
      (if w.length = (ProtocolGrid.schedule K family).secondRounds m ∧
        MeasuredSuffix.readAt K family h B ctx w (assembled K family h B p x) = some i then (1 : ℝ) else 0)) =
      SecondRootLaw.completedMass B Q (SecondPlan.ofParsed K family h B Q O) w i := by
  let P := SecondPlan.ofParsed K family h B Q O
  let g := fun z : RootTape B (count K family (m := m)) h (nz K family) =>
    rootPrior B (count K family (m := m)) h Q (nz K family) O.children z *
      (if SecondRootLaw.secondRead B P z.1 z.2 w = some i then (1 : ℝ) else 0)
  refine Eq.trans (b := ∑ x, g (eqv K family h B x)) (Finset.sum_congr rfl ?_) ?_
  · intro x _
    unfold g
    rw [← law]
    by_cases hx : x ∈ (residualLaw (family m) _ p).support
    · simp only [reads x hx,P]
    · have zero := (PMF.apply_eq_zero_iff _ _).2 hx
      simp [zero]
  · exact ((eqv K family h B).sum_comp g).trans (sum_read B h Q P w i)

private theorem assemble_shape {n d e : ℕ} (s : Shape) (p : Disclosure d s) (r : Residual n s) :
    let t := assemble (pad (m := n) (inputWidth n e)) s p r
    NativeTape.Reader.shapeOf t = s ∧ PlannedNative.PaddedSources n e t := by
  induction s with
  | source id q q' => exact ⟨rfl,⟨r.1,rfl⟩⟩
  | parent id q q' ar ch ih =>
    exact ⟨congrArg (Shape.parent id q q' ar) (funext fun j => (ih j (p.1 j) (r.1 j)).1),
      fun j => (ih j (p.1 j) (r.1 j)).2⟩

theorem of_disclosure {ctx : Transcript} (O : ParsedOpening.ParsedAt Q K family h B ctx)
    (p : Disclosure (D m) (shape K family h B)) (hp : p ∈ (publicLaw (family m) _).support)
    (σ pad₁ : Bits (count K family (m := m))) (a : Early K family (n := m) (messages := messages))
    (same : (earlyOnTree K family h B Q (firstFromDisclosure (imageCode (D := D) (n := m)) _ p) σ pad₁ a).1 = ctx)
    (pos : 0 < (earlyOnTree K family h B Q (firstFromDisclosure (imageCode (D := D) (n := m)) _ p) σ pad₁ a).2)
    (w : Transcript) (i : Bits (count K family (m := m))) :
    (∑ x, (residualLaw (family m) _ p x).toReal *
      (if w.length = (ProtocolGrid.schedule K family).secondRounds m ∧
        MeasuredSuffix.readAt K family h B ctx w (assembled K family h B p x) = some i then (1 : ℝ) else 0)) =
      SecondRootLaw.completedMass B Q (SecondPlan.ofParsed K family h B Q O) w i := by
  apply residual_eq Q K family h B O p w i
    (DisclosureOpened.parsed_residual_mass K family h B Q O p hp σ pad₁ a same pos.ne')
  intro x hx
  let t := assembled K family h B p x
  have ht := assemble_shape (e := D m) (shape K family h B) p x
  have readout := SecondNative.read_eq_of_shape K family h B O.children t ht.1 ht.2 w
  have coord := root_read B (count K family (m := m)) h (nz K family) p x
  have c₁ := congrArg Prod.fst coord
  have c₂ := congrArg Prod.snd coord
  change SecondNative.rootChildren B _ h t = _ at c₁
  change SecondNative.rootSeed B _ _ t = _ at c₂
  rw [c₁,c₂] at readout
  rw [DisclosureOpened.readAt_on_disclosure K family h B Q ctx p hp σ pad₁ a same pos.ne' x hx w]
  change (_ ∧ _ = some i) ↔ _ = some i
  rw [show SecondRootLaw.secondRead B (SecondPlan.ofParsed K family h B Q O) _ _ w = _ from readout.symm]
  by_cases full : w.length = (ProtocolGrid.schedule K family).secondRounds m <;> simp [full,SecondNative.nativeIndex,t]

end Selected
end
end OwfCommit.ConditionalRow
