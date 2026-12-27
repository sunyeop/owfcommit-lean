import OwfCommit.Quantum.ControlledOpening
import OwfCommit.Arguments.Soundness.EdgeDephasing
import OwfCommit.Arguments.Soundness.WireSoundness

/-!
# Soundness for encoded graph responses

The opening test mixes a coherent edge test with circuits for recorded transcripts. For the
recorded part, the gap equals half the weighted transition probability. A dilation of the
responses allows the one-round bound from collapse binding to be applied to the repeated
protocol.
-/
namespace OwfCommit.NativeWireSoundness

open ArgumentReduction Filter GraphSoundness ChallengeSoundness SequentialSoundness GraphInteraction
open scoped ENNReal

noncomputable section

/-- A finite mixture of fixed-transcript recorded circuits. The weights are
retained even when only a subnormalized input reaches a controlled test. -/
structure Histories (P : BitProtocol) (n : ℕ) where
  size : ℕ
  circuit : Fin size → ControlledOpening.Circuit P n
  weight : Fin size → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  mass : ∑ i, weight i ≤ 1

def Histories.test {P n} (H : Histories P n) : OpeningTest :=
  OpeningMixture.mix (fun i => (H.circuit i).openingTest) H.weight H.nonneg H.mass

def Histories.transition {P n} (H : Histories P n) : ℝ :=
  ∑ i, H.weight i * (H.circuit i).edgeControl.transition

theorem Histories.gap {P n} (H : Histories P n) : H.test.signedGap P n = H.transition / 2 :=
  ControlledOpening.signedGap_mix H.circuit H.weight H.nonneg H.mass

/-- Native edge tests identify the coherent path with physical dephasing and
the recorded path with a mixture of controlled circuits. -/
structure Edges (P : BitProtocol) (n : ℕ) (T : Tests) (M : ℕ) where
  slots : 0 < M
  dim : ℕ
  accepted : EdgeDephasing.AcceptedData P n dim M
  recorded : Fin M → Histories P n
  measured : MeasuredRecordLaw M
  first : accepted.hybrid 0 = T.joint
  last : accepted.hybrid M = measured.jointMass P n
  transition : ∀ i, measured.conflictMass P n i ≤ (recorded i).transition

def Edges.test {P n T M} (J : Edges P n T M) : OpeningTest :=
  OpeningMixture.selectedTest J.slots J.accepted.coherent (fun i => (J.recorded i).test)

def Edges.experiment {P n T M} (J : Edges P n T M) :
    EdgeExperiment T M (J.test.signedGap P n) where
  pos := J.slots
  hybrid := J.accepted.hybrid
  first := J.first
  last_nonneg := J.last ▸ J.measured.eventMass_nonneg (fun r => r.jointAccept P n)
  transition i := (J.recorded i).transition
  coverage := by
    rw [J.last]
    exact (J.measured.coverage P n).trans (Finset.sum_le_sum fun i _ => J.transition i)
  branches := by
    change OpeningMixture.score (OpeningMixture.selectedTest J.slots J.accepted.coherent _)
      P n false - OpeningMixture.score (OpeningMixture.selectedTest J.slots J.accepted.coherent _)
      P n true = _
    rw [OpeningMixture.score_selectedTest, OpeningMixture.score_selectedTest]
    let q (i : Fin M) (b : Bool) := OpeningMixture.score (J.accepted.coherent i) P n b
    let t (i : Fin M) (b : Bool) := OpeningMixture.score (J.recorded i).test P n b
    calc
      _ = (1 / 4) * (((∑ i, q i false) - ∑ i, q i true) / M) +
          (3 / 4) * (((∑ i, t i false) - ∑ i, t i true) / M) := by dsimp [q, t]; ring
      _ = _ := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        have hq (i : Fin M) : q i false - q i true = _ := J.accepted.coherentGap i
        have ht (i : Fin M) : t i false - t i true = _ := (J.recorded i).gap
        simp only [hq, ht]

/-- The response dilation interprets the selected-prefix run. The uniform
collapse attacker returns the native selected test at each realized length. -/
structure Dilation {K R} (D : WitnessPreservingReduction K R) (F : Machines R)
    (E : ExecutionModel) (P : BitProtocol) where
  tests : F.Program → ℕ → Tests
  born : ∀ A, ∀ᶠ n in atTop, ∀ b, (tests A n).accept b =
    ((F.selectedAgainst D WireSoundness.verifier A P n b) true).toReal
  slots : F.Program → ℕ → ℕ
  polynomial : ∀ A, ∃ k, ∀ᶠ n in atTop, slots A n ≤ (n+1)^k
  attacker : F.Program → E.Attack
  opening : ∀ A, ∀ᶠ n in atTop, ∃ J : Edges P n (tests A n) (slots A n),
    E.openingTest P (attacker A) n = J.test

theorem Dilation.oneRound {K R D F E P} (L : Dilation (K := K) (R := R) D F E P)
    (binding : CollapseBinding E P) (A : F.Program) :
    Negligible (fun n => ENNReal.ofReal ((L.tests A n).fair - 1 / 2)) := by
  apply oneRound_excess_negligible binding (L.tests A) (L.slots A) (L.polynomial A) (L.attacker A)
  exact (L.opening A).mono fun _ ⟨J, h⟩ => h ▸ ⟨J.experiment⟩

private theorem bothPassed (p : PMF (Bool × Bool)) :
    (p.map (fun r => r.1 && r.2)) true = p (true, true) := by
  rw [PMF.map_apply, tsum_eq_single (true, true)]
  · simp
  · rintro ⟨a, b⟩ hn
    cases a <;> cases b <;> simp_all

theorem repeated_of_oneRound {K R} (D : WitnessPreservingReduction K R) (F : Machines R)
    (P : BitProtocol) (tests : F.Program → ℕ → Tests)
    (born : ∀ A, ∀ᶠ n in atTop, ∀ b, (tests A n).accept b =
      ((F.selectedAgainst D WireSoundness.verifier A P n b) true).toReal)
    (oneRound : ∀ A, Negligible (fun n => ENNReal.ofReal ((tests A n).fair - 1/2)))
    (A : F.Program) :
    Negligible (fun n => (F.falseRuns WireSoundness.verifier).experiment D P A n true) := by
  let H := F.prefixes D WireSoundness.verifier A P
  have hreal : ∃ B : F.Program, ∀ᶠ n in atTop,
      (tests B n).fair = (H n).selectedAcceptance (logSquaredRounds n) := by
    refine ⟨A, (born A).mono fun n h => ?_⟩
    simpa only [H, Tests.fair, h] using (F.selectedAcceptance D WireSoundness.verifier A P n).symm
  have h := sequential_acceptance_negligible_logSquared oneRound H hreal
  refine h.congr fun n => ?_
  let p := (F.falseRuns WireSoundness.verifier).experiment D P A n
  have hround : logSquaredRounds n = logSquaredRounds n - 1 + 1 :=
    (Nat.sub_add_cancel (le_max_left 1 _)).symm
  have hpass : (p true).toReal = (H n).pass (logSquaredRounds n) := by
    dsimp only [p]
    rw [F.repeated_law, bothPassed]
    rw [← show (H n).pass (logSquaredRounds n - 1 + 1) =
      ((H n).trial (logSquaredRounds n - 1) (true, true)).toReal from rfl, ← hround]
  rw [← hpass]
  exact ENNReal.ofReal_toReal (p.apply_ne_top true)

theorem Dilation.sound {K R D F E P} (L : Dilation (K := K) (R := R) D F E P)
    (binding : CollapseBinding E P) (A : F.Program) :
    Negligible (fun n => (F.falseRuns WireSoundness.verifier).experiment D P A n true) :=
  repeated_of_oneRound D F P L.tests L.born (L.oneRound binding) A

end
end OwfCommit.NativeWireSoundness
