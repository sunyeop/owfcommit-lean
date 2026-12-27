import OwfCommit.Hashing.TargetReduction.Reduction
import OwfCommit.Recording.ResponseSampler.Law
import OwfCommit.Hashing.LengthPreserving.Target

/-! Register the projected classical experiment for the typed interpreter. The length transformation and all success comparisons preserve the public parameter. -/
namespace OwfCommit.TargetReductionTyped

open Filter TargetReduction
open TargetReductionPublic (base index)
open TargetReductionCompare (Response)
open TargetReductionPacket (family)
open LengthPreservingHashEndpoint (Instance compute)
open LengthPreservingHashSize (Size input)
open LengthPreservingHashField (square)
open UniformCollisionBackend (typedHash Attack)
open ResponseSamplerLaw (Samplable)
open LengthNormalization (Secure)
open FairTapeMachine (original WidthCode)
open UniformInverter (backend)
open scoped ENNReal
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable (L : Instance) {T : Type} (compile : T → Attack (base L))

abbrev typed := typedHash (base L) compile
abbrev labelled := UniformCollisionBackend.index (index L) compile

def reply (a : T) (n : ℕ) : Response L n := (typed L compile).baseResponse a n

theorem measured (a : T) (h : Samplable (labelled L compile) a) :
    Ready L (reply L compile a) := h

open private OwfCommit.NativeTargetHash.Family.baseCheck from OwfCommit.Hashing.NativeTargetHash

theorem experiment (a : T) (n : ℕ) :
    (typed L compile).baseExperiment n (PMF.uniformOfFintype _) ((typed L compile).baseResponse a n)
      true = probability L (reply L compile a) n := by
  unfold NativeTargetHash.Family.baseExperiment probability TargetReductionExperiment.game
  have e : (typed L compile).baseCheck n =
      TargetReductionExperiment.check (family (L.g n) n) := by
    funext k x z
    cases z <;> rfl
  rw [e]
  rfl

theorem typed_bound (h : ∀ a : T, Samplable (labelled L compile) a)
    (a : T) (k : ℕ)
    (freq : ∃ᶠ (n : ℕ) in atTop, (↑(n+1 : ℕ) : ℝ≥0∞)⁻¹ ^ k ≤
      (typed L compile).baseExperiment n (PMF.uniformOfFintype _) ((typed L compile).baseResponse a n)
      true) : ∃ (Q : FairTapeMachine.Code backend L.v) (j : ℕ), ∃ᶠ (n : ℕ) in atTop,
        (↑(n+1 : ℕ) : ℝ≥0∞)⁻¹ ^ j ≤ LengthPreservingHashGame.success L.g Q n := by
  apply reduce L (reply L compile a) (measured L compile a (h a)) k
  exact freq.mono fun n hn => hn.trans_eq (experiment L compile a n)

variable {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f) (W : WidthCode d) (S : Size d)

def equal : Instance where
  v := S.v
  program := S.program
  small := S.small
  increasing := S.increasing
  cube := S.cube
  g := square f (input S) S.output
  evaluator := (compute hf W S).choose
  total := (compute hf W S).choose_spec
  secure := LengthPreservingHashGame.oneWay f (input S) S.output hf S.program

variable (C : T → Attack (base (equal hf W S)))

theorem base_bound (h : ∀ a : T, Samplable (labelled (equal hf W S) C) a) :
    LengthPreservingHashTarget.Base f S (typed (equal hf W S) C) :=
  typed_bound (equal hf W S) C h

def target (h : ∀ a : T, Samplable (labelled (equal hf W S) C) a) :
    NativeTargetHash.ClassicalTargetReduction (typed (equal hf W S) C) (original backend d) f :=
  LengthPreservingHashTarget.target f S _ hf.outputLength (base_bound hf W S C h)

end
end OwfCommit.TargetReductionTyped
