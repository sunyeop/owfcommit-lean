import OwfCommit.Circuits.EffectBounds.Challenge
import OwfCommit.OneWayness.InverterValidExecution

/-! Specialization to the exact calibrated native family. Only rows of
the chosen copy change. The challenge, terminal test, padding, copy
selection and fresh initial register remain identical. -/
namespace OwfCommit.EffectBound

open NativeSenderOpening NativeCHVCompiler PublicHashKey CHVJointOracle
open InverterTapeTheorem InverterValidExecution PooledInverterSynthesis
open scoped Classical

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option maxRecDepth 2400
attribute [local irreducible] ProtocolGrid.schedule

open private OwfCommit.InverterTapeTheorem.average_le from OwfCommit.OneWayness.InverterTapeTheorem

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  (J : Interpreter) (reflectionFor : ∀ u : J.Program, Reflection (I := I) (f := f) J u)
  (ideal : ∃ (cfg : CHVDiscreteCut.Parameters) (δ : ℝ), 0 < δ ∧
    CHVIdealBound.LowerBound (I := I) (f := f) cfg δ)
  (u : J.Program) (sign : Bool) (k a : ℕ)

local notation "S" => InverterTapeTheorem.family J reflectionFor ideal u sign k a
local notation "cfg₀" => (CHVIdealBound.calibration ideal).cfg
local notation "ctx" => PMF.pure (0 : Fin 1)

variable {n : ℕ} (h : (ProtocolGrid.schedule I.wire f).normal n = true)
local notation "X" => ((S).measured.input n h).native
local notation "cut" => CHVDiscreteCut.depth (TreeSourceExtraction.pivots n (d n)) n a (cfg₀).cutoff

/-- A row implementation for each valid pair of component and copy at
this specific normal length. -/
abbrev FamilyRows := PooledInverterInstrument.Component I f n →
  PooledInverterInstrument.Repetition I f n → RowFamily X

variable (rows : FamilyRows J reflectionFor ideal u sign k a h)

def localRead : HeavyPooledInversion.Local I f n := fun c j y =>
  labels (runChallenge X c j ctx (rows c j) cut y) (X).recorder.circuit.initial

def familyNear (ε : ℝ) : Prop := ∀ c j p,
  NodesNear (idealRows X c j cfg₀ p) (rows c j p) ε

theorem local_success {ε : ℝ} (hε : 0 ≤ ε)
    (hrows : familyNear J reflectionFor ideal u sign k a h rows ε) (c j) (y : Bits (d n)) :
    success (f n) y (readAt J reflectionFor ideal u sign k a n c j y) ≤
    success (f n) y (localRead J reflectionFor ideal u sign k a h rows c j y) + (cut).val * ε := by
  unfold readAt
  rw [PooledInverterInstrument.native_readAt,MeasuredCHVFamily.Family.read_normal _ n h]
  have hs := challenge_success X c j ctx cut hε (hrows c j) y
  unfold runChallenge at hs
  rw [InverterInstrument.challenge_law] at hs
  exact hs

def rowRun (y : Bits (d n)) (tape : Tape I f n) : PMF (Option (Bits n)) :=
  (decode I f n tape).elim (PMF.pure none)
    (fun p => localRead J reflectionFor ideal u sign k a h rows p.1 p.2 y)

theorem tape_success {ε : ℝ} (hε : 0 ≤ ε)
    (hrows : familyNear J reflectionFor ideal u sign k a h rows ε) (y : Bits (d n)) (t : Tape I f n) :
    success (f n) y (nativeRun I f S n y t) ≤
    success (f n) y (rowRun J reflectionFor ideal u sign k a h rows y t) + (cut).val * ε := by
  rw [nativeRun_law,tapeRead,rowRun]
  cases decode I f n t with
  | none =>
    simp only [Option.elim_none]
    exact le_add_of_nonneg_right (by positivity)
  | some p =>
    exact local_success J reflectionFor ideal u sign k a h rows hε hrows p.1 p.2 y

theorem average_success {ε : ℝ} (hε : 0 ≤ ε)
    (hrows : familyNear J reflectionFor ideal u sign k a h rows ε) :
    validScore I f n (nativeRun I f S n) ≤
    validScore I f n (rowRun J reflectionFor ideal u sign k a h rows) + (cut).val * ε := by
  unfold validScore
  apply OwfCommit.InverterTapeTheorem.average_le
  intro x
  apply OwfCommit.InverterTapeTheorem.average_le
  intro t
  exact tape_success J reflectionFor ideal u sign k a h rows hε hrows (f n x) t.val

/-- A finite precision leaving half the inverse-power budget for all
other implementation errors. -/
def precision (m n t : ℕ) := 8 * (m+1) * (n+1)^t

theorem precision_pos (m n t : ℕ) : 0 < precision m n t := by
  unfold precision
  positivity

theorem total_loss {m ℓ : ℕ} (hℓ : ℓ ≤ m) (n t : ℕ) :
    (ℓ : ℝ) * (4 * (precision m n t : ℝ)⁻¹) ≤ inversePower n t / 2 := by
  unfold precision inversePower
  push_cast
  rw [inv_pow]
  field_simp
  linarith [show (ℓ:ℝ) ≤ m by exact_mod_cast hℓ]

theorem average_precision (t : ℕ)
    (hrows : familyNear J reflectionFor ideal u sign k a h rows
      (4 * (precision (TreeSourceExtraction.pivots n (d n)) n t : ℝ)⁻¹)) :
    validScore I f n (nativeRun I f S n) ≤
    validScore I f n (rowRun J reflectionFor ideal u sign k a h rows) + inversePower n t / 2 := by
  refine (average_success J reflectionFor ideal u sign k a h rows (by positivity) hrows).trans ?_
  exact add_le_add le_rfl (total_loss (Nat.le_of_lt_succ (cut).isLt) n t)

end
end OwfCommit.EffectBound
