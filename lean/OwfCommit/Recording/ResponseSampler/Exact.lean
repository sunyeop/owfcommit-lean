import OwfCommit.Recording.ResponseSampler.Built

/-! A single code realizes the entire conditional distribution, including all failures. -/
namespace OwfCommit.ResponseSamplerExact

open Filter NativeTargetHash
open PublicHashKey (Index)
open FairTapeMachine (Code append WidthCode)
open UniformInverter (backend)
open LengthPreservingHashRead (observe)
open ResponseSamplerLaw (input)
open ResponseSamplerTrial (joint pairWidth injected assign trial response finish choice supplied)
open ResponseSamplerWidth (pairCode suppliedCode choiceCode inputCode)
open ResponseSamplerFlow (Case size message)
open ResponseSamplerCompute (valid candidate)
open UniformCollisionBackend (Attack index typedHash)
open UniformCollisionPublic (heavyCode)
open TargetReductionRealize (sealed kernel challenge)
open TargetReductionMeasured (Exact Realization)
open TargetReductionTransport (after)
open ResponseSamplerEngine (Engine budget law)
open ResponseSamplerMix (Feed)
open TargetReductionMean (uniform_real avg)
open UniformCollisionRegistration (Request compileRequest)
open ResponseSamplerPlacement (Available)
open TargetReductionRequest (registered power)
open SenderMachine (interpreter)
open SenderMemoryDilation (native)
open LengthNormalization (Secure)
open HonestImplementationWidth (polynomial)
open private OwfCommit.HeavyWitnessInstrument.option_pmf_ext from OwfCommit.Recording.HeavySources.WitnessInstrument
open scoped Classical ENNReal

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3200
set_option maxHeartbeats 1600000
attribute [local irreducible] ProtocolGrid.schedule ExchangeGrammar.rule

variable {d w : ℕ → ℕ} {F : Family} {I : Index F} {f : FunctionFamily d}

section
variable {N : ℕ} {p k e : Case w N → ℕ}
    {normal : ∀ i : Case w N, (ProtocolGrid.schedule I.wire f).normal (size i) = true}
    {sign : Case w N → Bool}
    {Q : ∀ i : Case w N, PublicModel.Recorder I f (size i) (normal i) (sign i)}
    (E : ∀ i : Case w N, Engine (Q i) (p i) (k i))
    (hw : ∀ i, (Q i).W = 2^(e i)) (feed : Feed I w)

theorem jointSampler (W : WidthCode w) (attack : Attack F)
    (reg : ∀ i, attack (size i) = heavyCode (Q i) (e i) (hw i))
    (H : Exact E hw feed)
    (S : MeasuredProgramSpec.Specification size message (fun i => budget (E i)) (sealed E hw feed)) :
    ∃ T : Code backend w, ∀ᶠ n in atTop, ∀ u,
      joint (attack n) (fun x => I.wire.read n (feed n u x)) = observe T n (pairWidth F n) u := by
  obtain ⟨T,ok⟩ := ResponseSamplerFlow.execute W (MeasuredProgramEndpoint.compile S)
  refine ⟨T,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn v
  let i : Case w N := ⟨⟨n,v⟩,hn⟩
  have draw : joint (attack (size i)) (challenge (I := I) feed i) =
      (PMF.uniformOfFintype _).bind (kernel (Q := Q) hw feed i) := by
    rw [reg i]
    exact law (hw i) (challenge (I := I) feed i)
  apply OwfCommit.HeavyWitnessInstrument.option_pmf_ext
  intro x
  apply (ENNReal.toReal_eq_toReal_iff' ((joint _ _).apply_ne_top _)
    ((observe T n (pairWidth F n) v).apply_ne_top _)).mp
  change (joint (attack (size i)) (challenge (I := I) feed i) (some x)).toReal = _
  rw [ok i (some x),draw,uniform_real]
  simp only [avg,MeasuredProgramSpec.average]
  simp [Bits,div_eq_mul_inv,mul_comm,-PMF.map_apply]
  apply Finset.sum_congr rfl
  intro b _
  rw [sealed,ResponseSamplerSeal.mass]
  exact H i b x

end

section
variable {T : Type} {compile : T → Attack F} {A : T}

theorem selector (C : IndexedWireHash.Code I)
    (h : ∃ P : Code backend (supplied I), ∀ᶠ n in atTop, ∀ u,
      injected I (compile A n) u = observe P n (pairWidth F n) u) :
    ∃ Q : Code backend (input I), ∀ᶠ n in atTop,
      ∀ (key : Bits (I.length n)) (y : Bits (F.input n)),
        (typedHash F compile).baseResponse A n (I.index n key) y =
          observe Q n (F.input n) (append key y) := by
  obtain ⟨P,ok⟩ := h
  obtain ⟨Q,mapQ⟩ := after (@SamplerOutputMap.map) P (suppliedCode C) (pairCode C)
    C.inputWidth (finish I) (candidate C)
  obtain ⟨R,runR⟩ := ResponseSamplerGuard.guard (valid C) Q
  refine ⟨.fair (polynomial (inputCode C)) (polynomial (choiceCode C)) (choiceCode C) R,?_⟩
  filter_upwards [ok] with n H key y
  rw [response,observe]
  congr 1
  funext t
  rw [runR,mapQ,trial,H]

end

/-- The exact realization uses a single code at every sufficiently large normal length.
    Equality includes the failure event. -/
theorem sampler (hf : Secure f) (C : IndexedWireHash.Code I) (W : WidthCode d)
    {q : ℕ+} {a : Request interpreter} (H : Available I f q a) :
    ∃ P : Code backend (input I), ∀ᶠ n in atTop,
      ∀ (key : Bits (I.length n)) (y : Bits (F.input n)),
        (typedHash F (compileRequest I f interpreter (native I f) q)).baseResponse a n
          (I.index n key) y = observe P n (F.input n) (append key y) := by
  obtain ⟨R⟩ := ResponseSamplerBuilt.realization hf C W H
  apply selector (compile := compileRequest I f interpreter (native I f) q) (A := a) C
  exact jointSampler R.engine
    (fun i => power I f interpreter (native I f) q a (size i) (R.large.trans i.property)) (assign I)
    (suppliedCode C) (compileRequest I f interpreter (native I f) q a)
    (fun i => registered I f interpreter (native I f) q a (size i) (R.large.trans i.property))
    R.live R.meter

end
end OwfCommit.ResponseSamplerExact
