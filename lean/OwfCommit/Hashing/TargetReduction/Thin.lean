import OwfCommit.Hashing.TargetReduction.Experiment
import OwfCommit.Hashing.TargetReduction.Bucket
import OwfCommit.Hashing.LengthPreserving.Endpoint
import OwfCommit.OneWayness.Normalization.Emit
import OwfCommit.Binding.Reduction.PublicModelAsymptotic

/-! The equal-length one-way assumption makes the thinness condition automatic. The independent sampler uses a finite controller and emits a basis preparation of exactly the longer public length. -/
namespace OwfCommit.TargetReductionThin

open Filter TargetReductionMean TargetReductionBucket
open LengthPreservingHashEndpoint (Instance)
open LengthPreservingHashRead (observe point)
open LengthPreservingHashGame (success test)
open NormalizationInput (Input inputs pieces split_append)
open WordAlgorithmGrowth (Poly)
open UniformInverter (backend QuantumCode)
open FairTapeMachine (Code)
open PooledInverterSynthesis (Polynomial)
open NormalizationBasis (layout block tagged read)
open scoped ENNReal
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable (L : Instance)

theorem independent :
    ∃ P : Code backend L.v, ∀ n y, observe P n (L.v n) y =
      (PMF.uniformOfFintype (Bits (L.v n))).bind fun x => PMF.pure (some x) := by
  let w := fun n => L.v n + L.v n
  have hw : Polynomial w := Poly.add (show Poly id L.v from L.small) L.small
  obtain ⟨input,N,V⟩ := inputs hw
  let tape := fun x : Input w => ((TwoPhaseCommitment.splitTape (L.v x.1) (L.v x.1)) x.2).2
  have S := WordAlgorithmWidth.invoke L.program input N
  have T := (pieces (a := fun x : Input w => L.v x.1) (v := fun x => x.2) input S V).2
  have B := NormalizationEmit.marked (x := tape) input T
  obtain ⟨M,exec⟩ := WordAlgorithmRelease.machine B (WordAlgorithmFlush.fits_of_computes B input)
  let Q : QuantumCode w := ⟨M,layout,.chronological,hw⟩
  refine ⟨.fair L.small L.small L.program (.call Q),fun n y => ?_⟩
  rw [observe]
  apply congrArg (PMF.bind _)
  funext t
  let x : Input w := ⟨n,FairTapeMachine.append y t⟩
  have eq : tape x = t := by simp only [tape,x,split_append]
  obtain ⟨o,run,out⟩ := exec x
  rw [eq] at out
  have parsed : Q.parsed n x.2 = some (block (tagged t)) :=
    Q.parsed_of_output n x.2 run (by rw [out,GateStream.decode_encode])
  change point Q n (L.v n) x.2 = _
  rw [point,parsed]
  exact read t

theorem avg_law {P : Code backend L.v}
    (run : ∀ n y, observe P n (L.v n) y =
      (PMF.uniformOfFintype (Bits (L.v n))).bind fun x => PMF.pure (some x)) (n : ℕ) :
    (success L.g P n).toReal = avg (freq (L.g n)) := by
  rw [success,uniform_real]
  apply avg_congr
  intro x
  rw [run,PMF.map_bind,uniform_real]
  apply avg_congr
  intro z
  by_cases d : L.g n x = L.g n z
  · simp [PMF.pure_map,test,d,mark_yes]
  · simp [PMF.pure_map,test,Ne.symm d,mark_no d]

theorem square {v : ℕ} (g : Bits v → Bits v) (x : Bits v) :
    freq g x ^ 2 ≤ avg (freq g) := by
  rw [pow_two]
  conv_lhs => lhs; unfold freq
  rw [← avg_mul]
  apply avg_mono
  intro z
  by_cases d : g x = g z
  · rw [mark_yes d,one_mul]
    simp only [freq,d,le_refl]
  · rw [mark_no d,zero_mul]
    exact (freq_pos _ _).le

theorem eventually : ∀ᶠ n in atTop, Thin (L.g n) := by
  obtain ⟨P,run⟩ := independent L
  filter_upwards [PublicModelAsymptotic.eventually_toReal_lt (L.secure P) 1,
    eventually_ge_atTop (3:ℕ)] with n h hn
  rw [avg_law L run] at h
  have e : inversePower n 1 ≤ (1:ℝ)/4 := by
    rw [inversePower,pow_one,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 4 ≤ n+1 by omega))
  intro x
  nlinarith [square (L.g n) x]

end
end OwfCommit.TargetReductionThin
