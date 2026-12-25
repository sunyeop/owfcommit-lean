import V19TargetProofReduction
import V19ResponderProofLaw
import V19LengthProofTarget

/-! Register the projected classical experiment for the typed interpreter. The length transformation and all success comparisons preserve the public parameter. -/
namespace OwfCommit.V19TargetProofTyped

open Filter V19TargetProofReduction
open V19TargetProofPublic (base index)
open V19TargetProofCompare (Response)
open V19TargetProofPacket (family)
open V19LengthProofEndpoint (Instance compute)
open V19LengthProofSize (Size input)
open V19LengthProofField (square)
open V19UniformCollisionBackend (typedHash Attack)
open V19ResponderProofLaw (Samplable)
open V19PadProofNormalize (Secure)
open V19FairTapeMachine (original WidthCode)
open V19UniformInverter (backend)
open scoped ENNReal
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable (L : Instance) {T : Type} (compile : T → Attack (base L))

abbrev typed := typedHash (base L) compile
abbrev labelled := V19UniformCollisionBackend.index (index L) compile

def reply (a : T) (n : ℕ) : Response L n := (typed L compile).baseResponse a n

theorem measured (a : T) (h : Samplable (labelled L compile) a) :
    Ready L (reply L compile a) := h

open private OwfCommit.NativeTargetHash.Family.baseCheck from NativeTargetHash

theorem experiment (a : T) (n : ℕ) :
    (typed L compile).baseExperiment n (PMF.uniformOfFintype _) ((typed L compile).baseResponse a n)
      true = probability L (reply L compile a) n := by
  unfold NativeTargetHash.Family.baseExperiment probability V19TargetProofExperiment.game
  have e : (typed L compile).baseCheck n =
      V19TargetProofExperiment.check (family (L.g n) n) := by
    funext k x z
    cases z <;> rfl
  rw [e]
  rfl

theorem typed_bound (h : ∀ a : T, Samplable (labelled L compile) a)
    (a : T) (k : ℕ)
    (freq : ∃ᶠ (n : ℕ) in atTop, (↑(n+1 : ℕ) : ℝ≥0∞)⁻¹ ^ k ≤
      (typed L compile).baseExperiment n (PMF.uniformOfFintype _) ((typed L compile).baseResponse a n)
      true) : ∃ (Q : V19FairTapeMachine.Code backend L.v) (j : ℕ), ∃ᶠ (n : ℕ) in atTop,
        (↑(n+1 : ℕ) : ℝ≥0∞)⁻¹ ^ j ≤ V19LengthProofGame.success L.g Q n := by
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
  secure := V19LengthProofGame.oneWay f (input S) S.output hf S.program

variable (C : T → Attack (base (equal hf W S)))

theorem base_bound (h : ∀ a : T, Samplable (labelled (equal hf W S) C) a) :
    V19LengthProofTarget.Base f S (typed (equal hf W S) C) :=
  typed_bound (equal hf W S) C h

def target (h : ∀ a : T, Samplable (labelled (equal hf W S) C) a) :
    NativeTargetHash.ClassicalTargetReduction (typed (equal hf W S) C) (original backend d) f :=
  V19LengthProofTarget.target f S _ hf.outputLength (base_bound hf W S C h)

end
end OwfCommit.V19TargetProofTyped
