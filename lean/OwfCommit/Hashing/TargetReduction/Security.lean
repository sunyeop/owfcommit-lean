import OwfCommit.Hashing.TargetReduction.Typed
import OwfCommit.Recording.ResponseSampler.Endpoint

/-! Uniform and chosen classical target security for the explicit compressing family. The first statement quantifies directly over all finite-table quantum programs. The second permits two stages with a private quantum register and a measured classical challenge. -/
namespace OwfCommit.TargetReductionSecurity

open Filter NativeTargetHash
open PublicHashKey (Index)
open TargetReduction (Ready probability reduce)
open TargetReductionPublic (base index gap)
open TargetReductionPacket (block)
open TargetReductionTape (data)
open TargetReductionTyped (equal)
open LengthPreservingHashEndpoint (Instance)
open LengthPreservingHashSize (Size exists_size)
open LengthNormalization (Secure normalized)
open FairTapeMachine (Code WidthCode append)
open UniformInverter (backend)
open LengthPreservingHashRead (observe)
open UniformCollisionBackend (Attack programGame)
open ResponseSamplerMix (Feed Runs)
open ResponseSamplerLaw (input)
open TargetReductionTransport (Routine)
open scoped ENNReal
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {F : Family} (I : Index F)

def uniformGame (P : Code backend (input I)) (n : ℕ) : ℝ≥0∞ :=
  F.baseExperiment n (PMF.uniformOfFintype _) (fun k x =>
    observe P n (F.input n) (append ((I.index n).symm k) x)) true

def UniformTarget : Prop :=
  ∀ P : Code backend (input I), Negligible (uniformGame I P)

def TwoStage (A : Attack F) : Prop :=
  ∀ {w : ℕ → ℕ}, WidthCode w → ∀ f : Feed I w,
    Routine (a := w) (b := F.width) (v := input I) f → Runs I A f

def ChosenTarget : Prop :=
  ∀ A : Attack F, TwoStage I A → Negligible (fun n => programGame (A n) true)

variable (L : Instance)

theorem gap_lower (n : ℕ) : (base L).output n + n + 1 ≤ (base L).input n := by
  have v : 0 < L.v n := lt_of_lt_of_le (by positivity) (L.cube n)
  have h : n+1 ≤ block (L.v n) n := by
    unfold block TargetReductionPacket.number TargetReductionConcentration.copies
    exact (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_mul_of_pos_right _ v)
  have g := gap L n
  omega

theorem rare (A : ∀ n, TargetReductionCompare.Response L n) (h : Ready L A) :
    Negligible (probability L A) := by
  apply negligible_iff_eventually_lt_inv_pow.mpr
  intro k
  by_contra bad
  have p : ∃ᶠ (n : ℕ) in atTop, (↑(n+1 : ℕ) : ℝ≥0∞)⁻¹ ^ k ≤ probability L A n := by
    simpa only [not_eventually,not_lt] using bad
  obtain ⟨Q,j,hj⟩ := reduce L A h k p
  obtain ⟨n,lo,hi⟩ := (hj.and_eventually
    (negligible_iff_eventually_lt_inv_pow.mp (L.secure Q) j)).exists
  exact (not_lt_of_ge lo) hi

open private OwfCommit.NativeTargetHash.Family.baseCheck from OwfCommit.Hashing.NativeTargetHash

theorem uniform : UniformTarget (index L) := by
  intro P
  let A := fun n (k : (base L).Key n) (x : Bits ((base L).input n)) =>
    observe P n (data L n) (append (((index L).index n).symm k) x)
  have h : Ready L A := by
    intro j
    refine ⟨P,Eventually.of_forall fun n _ _ _ => ?_⟩
    exact le_add_of_nonneg_right (PublicModelAsymptotic.inverse_pos n j).le
  have eq : uniformGame (index L) P = probability L A := by
    funext n
    unfold uniformGame Family.baseExperiment probability TargetReductionExperiment.game
    have e : (base L).baseCheck n =
        TargetReductionExperiment.check (TargetReductionPacket.family (L.g n) n) := by
      funext k x z
      cases z <;> rfl
    rw [e]
    rfl
  rw [eq]
  exact rare L A h

variable {d : ℕ → ℕ} {f : FunctionFamily d}

theorem chosen (hf : Secure f) (W : WidthCode d) (S : Size d) :
    ChosenTarget (index (equal hf W S)) := by
  intro A h
  let C : Unit → Attack (base (equal hf W S)) := fun _ => A
  have t := TargetReductionTyped.target hf W S C (fun a =>
    ResponseSamplerEndpoint.ofUniform (compile := C) (A := a)
      (TargetReductionCode.code (equal hf W S)) h)
  exact UniformCollisionRegistration.negligible C hf t ()

theorem construction (hf : Secure f) :
    ∃ (H : Family) (J : Index H), Nonempty (IndexedWireHash.Code J) ∧
      (∀ n, H.output n + n + 1 ≤ H.input n) ∧ UniformTarget J ∧ ChosenTarget J := by
  let N := normalized hf
  obtain ⟨S⟩ := exists_size N.secure.outputLength
  let G := equal N.secure N.code S
  exact ⟨base G,index G,⟨TargetReductionCode.code G⟩,gap_lower G,uniform G,chosen N.secure N.code S⟩

end
end OwfCommit.TargetReductionSecurity
