import OwfCommit.Recording.ResponseSampler.Mix
import OwfCommit.Circuits.MeasuredPrograms.Spec
import OwfCommit.Recording.HeavySources.WitnessInstrument

/-! A compiled adaptive sampler gives one uniform program for all public keys and targets. Pointwise equality on present outputs also fixes the failure mass. -/
namespace OwfCommit.ResponseSamplerFlow

open Filter NativeTargetHash
open PublicHashKey (Index)
open FairTapeMachine (Code append WidthCode)
open UniformInverter (backend)
open LengthPreservingHashRead (observe)
open scoped Classical ENNReal

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open ResponseSamplerMix (Runs Feed)
open ResponseSamplerTrial (joint pairWidth)
open UniformCollisionBackend (Attack)
open UniformInverter (QuantumCode inputWord)
open NormalizationBasis (layout)
open MeasuredProgramSpec (Specification Compiled)
open MeasuredProgramPlan (probability)
open NormalizationInput (Input wire sec inputs)
open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmFlush WordAlgorithmGrowth WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticPacket (cat)
open HonestImplementationBits (len width)
open HonestImplementationWidth (polynomial)
open TargetReductionMean (uniform_real avg)
open private OwfCommit.HeavyWitnessInstrument.option_pmf_ext from OwfCommit.Recording.HeavySources.WitnessInstrument

variable {F : Family} {I : Index F} {w : ℕ → ℕ}

abbrev Case (w : ℕ → ℕ) (N : ℕ) := {i : Input w // N ≤ i.1}

abbrev size {N : ℕ} (i : Case w N) := i.val.1
abbrev message {N : ℕ} (i : Case w N) := wire i.val

variable {N : ℕ} {p k c t : Case w N → ℕ}
  {P : MeasuredProgramSpec.Family p k c (fun i => F.width (size i) + F.width (size i))}

theorem execute (A : WidthCode w) (built : Compiled size message t P) :
    ∃ Q : Code backend w, ∀ i : Case w N, ∀ y,
      (observe Q (size i) (pairWidth F (size i)) i.val.2 y).toReal =
        MeasuredProgramSpec.average t P i y := by
  obtain ⟨L,B,ok⟩ := built
  have fit := (inputs (polynomial A)).1.restrict (@Subtype.val _ (fun i : Input w => N ≤ i.1))
  obtain ⟨M,exec⟩ := machine B (fits_of_computes B fit)
  let Q : QuantumCode w := ⟨M,layout,.chronological,polynomial A⟩
  refine ⟨.call Q,fun i y => ?_⟩
  obtain ⟨z,run,hz⟩ := exec i
  have parse : Q.parsed (size i) i.val.2 = some (L i) :=
    Q.parsed_of_output _ _ run (by rw [hz,GateStream.decode_encode])
  change (LengthPreservingHashRead.point Q (size i) _ i.val.2 y).toReal = _
  rw [LengthPreservingHashRead.point,parse]
  exact (ok i).2.2.2 y

theorem runs (A : WidthCode w) (attack : Attack F) (feed : Feed I w)
    (built : Compiled size message t P)
    (K : ∀ i : Case w N, Bits (c i) → PMF (Option (Bits (pairWidth F (size i)))))
    (draw : ∀ i : Case w N,
      joint (attack (size i)) (fun x => I.wire.read (size i) (feed (size i) i.val.2 x)) =
        (PMF.uniformOfFintype _).bind (K i))
    (live : ∀ (i : Case w N) b x,
      (K i b (some x)).toReal = probability (P i b) (t i) (some x) 0) :
    Runs I attack feed := by
  obtain ⟨Q,ok⟩ := execute A built
  intro j
  refine ⟨Q,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn v test
  let i : Case w N := ⟨⟨n,v⟩,hn⟩
  have exactLaw : joint (attack n) (fun x => I.wire.read n (feed n v x)) =
      observe Q n (pairWidth F n) v := by
    apply OwfCommit.HeavyWitnessInstrument.option_pmf_ext
    intro x
    apply (ENNReal.toReal_eq_toReal_iff' ((joint _ _).apply_ne_top _)
      ((observe Q n (pairWidth F n) v).apply_ne_top _)).mp
    have h := draw i
    change (joint (attack n) (fun y => I.wire.read n (feed n v y)) (some x)).toReal = _
    rw [ok i (some x),h,uniform_real]
    simp only [avg,MeasuredProgramSpec.average]
    simp [Bits,div_eq_mul_inv,mul_comm]
    exact Finset.sum_congr rfl fun b _ => live i b x
  rw [exactLaw]
  exact le_add_of_nonneg_right (by unfold inversePower; positivity)

end
end OwfCommit.ResponseSamplerFlow
