import OwfCommit.Opening.Framing.Hardware

/-! Transport only calls inside the public clock. The first operation may initialize its own private register and need only match the correct distribution after its measurement. -/
namespace OwfCommit.ArgumentImplementationPrefix

open ClassicalInteraction NativeSenderOpening PrefixExecution ProverInstruments
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

open private OwfCommit.OpeningReached.bind_congr_support from OwfCommit.Opening.OpeningReached
open private OwfCommit.OpeningFramingTransfer.mean_gap from OwfCommit.Opening.Framing.Transfer
open private OwfCommit.NativeSenderOpening.abortTest from OwfCommit.Binding.NativeSenderOpening

structure Prefix (C B : Circuit) (P : BitProtocol) (n : ℕ) (live : Transcript → Bool) where
  control : C.Control → B.Control
  state : State C.memory → State B.memory
  first : (B.send 0 [] B.control).run B.initial =
    ((C.send 0 [] C.control).run C.initial).map
      (Option.map fun (m,c,ρ) => (m,control c,state ρ))
  next : ∀ j, j+1 < P.rounds n → ∀ p : Position C P n, Reached C P n live (j+1) p →
    (B.send (j+1) p.transcript (control p.control)).run (state p.state) =
      ((C.send (j+1) p.transcript p.control).run p.state).map
        (Option.map fun (m,c,ρ) => (m,control c,state ρ))

namespace Prefix
variable {C B : Circuit} {P : BitProtocol} {n : ℕ} {live : Transcript → Bool}
  (E : Prefix C B P n live)

def position (p : Position C P n) : Position B P n :=
  ⟨p.tape,p.transcript,E.control p.control,E.state p.state⟩

def atStep : ℕ → Position C P n → Position B P n
  | 0,p => start B P n p.tape
  | _+1,p => E.position p

theorem transition {j : ℕ} (clock : j < P.rounds n) {p : Position C P n}
    (reach : Reached C P n live j p) :
    (process B P n live).step j (E.atStep j p) =
      ((process C P n live).step j p).map (Option.map E.position) := by
  have matchState :
      (B.send j (E.atStep j p).transcript (E.atStep j p).control).run (E.atStep j p).state =
      ((C.send j p.transcript p.control).run p.state).map
        (Option.map fun (m,c,ρ) => (m,E.control c,E.state ρ)) := by
    cases j with
    | zero => cases reach; exact E.first
    | succ j => exact E.next j clock p reach
  have tape : (E.atStep j p).tape = p.tape := by cases j <;> rfl
  have transcript : (E.atStep j p).transcript = p.transcript := by
    cases j with
    | zero => cases reach; rfl
    | succ => rfl
  simp only [process,matchState,PMF.map_comp]
  apply congrArg (PMF.map · _)
  funext z
  rcases z with _ | ⟨m,c,ρ⟩
  · rfl
  · simp only [Function.comp_apply,Option.map_some,reply,exchange,tape,transcript]
    split <;> rfl

theorem process_eq (j : ℕ) (clock : j ≤ P.rounds n) :
    (process B P n live).run j =
      ((process C P n live).run j).map (Option.map (E.atStep j)) := by
  induction j with
  | zero =>
    simp only [Process.run,process,PMF.map_comp]
    rfl
  | succ j ih =>
    rw [Process.run,Process.run,ih (Nat.le_of_succ_le clock),PMF.bind_map,PMF.map_bind]
    apply OwfCommit.OpeningReached.bind_congr_support
    rintro (_|p) hit
    · simp [Process.advance,PMF.pure_map]
    · exact E.transition clock ((reached_iff_support C P n live j p).mpr hit)

theorem run_eq (pos : 0 < P.rounds n) :
    run B P n live = (run C P n live).map (Option.map E.position) := by
  have atEnd : E.atStep (P.rounds n) = E.position := by
    cases eq : P.rounds n with
    | zero => omega
    | succ j => rfl
  exact (E.process_eq (P.rounds n) le_rfl).trans (by rw [atEnd])

theorem gap (pos : 0 < P.rounds n) :
    (test B P n live).signedGap P n =
      MarkedMass.mean (run C P n live) (index C P n live)
        (fun o => (endTest B P n (o.map E.position)).signedGap P n) := by
  rw [OwfCommit.OpeningFramingTransfer.mean_gap,
    MarkedMass.mean_map _ (index C P n live) _ (E.run_eq pos)]

theorem lower (pos : 0 < P.rounds n) (scale err : ℝ) (nonneg : 0 ≤ err)
    (final : ∀ p : Position C P n, Reached C P n live (P.rounds n) p →
      scale * (localTest C P n p).signedGap P n ≤
        (localTest B P n (E.position p)).signedGap P n + err) :
    scale * (test C P n live).signedGap P n ≤ (test B P n live).signedGap P n + err := by
  rw [E.gap pos,OwfCommit.OpeningFramingTransfer.mean_gap]
  let μ := run C P n live
  let e := index C P n live
  have paid : err = ∑ i, ProverResponseLaw.prefixWeight μ e i * err := by
    rw [← Finset.sum_mul,ProverResponseLaw.prefixWeight_sum,one_mul]
  conv_rhs => rhs; rw [paid]
  unfold MarkedMass.mean
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm,← mul_add]
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  have h := (e i).property
  change scale * (endTest C P n (e i).val).signedGap P n ≤
    (endTest B P n ((e i).val.map E.position)).signedGap P n + err
  cases eq : (e i).val with
  | none =>
    change scale * OwfCommit.NativeSenderOpening.abortTest.signedGap P n ≤
      OwfCommit.NativeSenderOpening.abortTest.signedGap P n + err
    have zero : OwfCommit.NativeSenderOpening.abortTest.signedGap P n = 0 := by
      rw [OpeningTest.signedGap_eq_trace_validCrossBitTerms]
      simp [OwfCommit.NativeSenderOpening.abortTest]
    simpa only [zero,mul_zero,zero_add] using nonneg
  | some p =>
    rw [eq] at h
    exact final p ((reached_iff_support C P n live _ p).mpr h)

end Prefix
end
end OwfCommit.ArgumentImplementationPrefix
