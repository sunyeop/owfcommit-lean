import OwfCommit.Circuits.Uniform.CanonicalBytes
import OwfCommit.Circuits.Uniform.Canonical
import OwfCommit.Commitment.ExponentialHiding

/-!
# Inversion hardness for printers without a validity certificate

A malformed command, illegal address or insufficient width makes the trial
fail. A uniform repair leaves every valid description unchanged and replaces
each invalid one by an identity circuit of sufficient width. The replacement
may succeed on some inputs, which gives the inequality needed for hardness.
-/
namespace OwfCommit.CanonicalCircuit

open UniformTuringMachine (Polynomial unary_iff computes_iff)
open CircuitStandard (Width)
open WordAlgorithmPair (pack pair mk)
open WordAlgorithmCalc (Computes identity)
open WordAlgorithmJoin (digits plus)
open WordAlgorithmFlush (fits_of_computes)
open CircuitBasis (publicFits)
open WordAlgorithmPredicate (Checks iteWord)
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 790000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} {w : ℕ → Message}

def clean (d : ℕ → ℕ) (n : ℕ) : Packet := ⟨d n+n,[]⟩

def allowed (d : ℕ → ℕ) (w : ℕ → Message) (n : ℕ) :=
  portCheck (pack (d n) (pack n (w n)))

def repair (d : ℕ → ℕ) (w : ℕ → Message) (n : ℕ) : Message :=
  if allowed d w n then w n else (clean d n).code

theorem retained {n : ℕ} (h : Usable (w n) (d n) n) :
    repair d w n = w n := by
  exact ite_eq_left ((portCheck_iff _ _ _).mpr h)

theorem valid_repair (d : ℕ → ℕ) (w : ℕ → Message) (n : ℕ) :
    Usable (repair d w n) (d n) n := by
  by_cases h : Usable (w n) (d n) n
  · rw [retained h]
    exact h
  have e : allowed d w n ≠ true := fun a => h ((portCheck_iff _ _ _).mp a)
  rw [repair,ite_eq_right e]
  exact ⟨(clean d n).placed, readCircuit_iff.mpr ⟨_,rfl,rfl⟩, Nat.le_add_right _ _,
    Nat.le_add_left _ _⟩

theorem admissible_repair (hd : Width d)
    (hw : Polynomial id (fun n => List.replicate n true) w) :
    Admissible d (repair d w) := by
  refine ⟨(unary_iff _).mpr (CircuitTMReverse.Uniform.of_computes ?_),valid_repair d w⟩
  have D : Computes id (digits id) (digits d) := CircuitTMReverse.Uniform.computes hd
  have W := ((unary_iff _).mp hw).computes
  have Y := mk publicFits D (mk publicFits (identity _ _) W)
  have T := Y.seq (((computes_iff _).mp portCheck_time).restrict
    (pair d (pair id w)) |>.raise (fits_of_computes Y publicFits))
  have test : Checks id (digits id) (fun n => allowed d w n = true) :=
    T.output (fun n => by simp [allowed,pair])
  have C : Computes id (digits id) (fun n => (clean d n).code) :=
    mk publicFits (plus publicFits D (identity _ _))
      (WordAlgorithmRelease.literal publicFits [false])
  exact iteWord publicFits test W C

theorem answers_repair (hd : Width d)
    (hw : Polynomial id (fun n => List.replicate n true) w) (n : ℕ)
    (ok : Usable (w n) (d n) n) (y : Bits (d n)) :
    execute (w n) n y =
      some ((ofBytes d (repair d w) (admissible_repair hd hw)).answers n y) := by
  rw [← execute_ofBytes (admissible_repair hd hw),retained ok]

def score (w : ℕ → Message) (f : FunctionFamily d) (n : ℕ) : ℝ≥0∞ :=
  ((PMF.uniformOfFintype (Bits n)).bind fun x =>
    match execute (w n) n (f n x) with
    | none => PMF.pure false
    | some μ => μ.map (fun z => decide (f n z = f n x))) true

/--
Every polynomial-time unary printer has negligible inversion success, with
zero credit for malformed descriptions.
-/
def PrintedHard (f : FunctionFamily d) : Prop :=
  ∀ w, Polynomial id (fun n => List.replicate n true) w → Negligible (score w f)

theorem Family.score_serialized (A : Family d) (f : FunctionFamily d) :
    score A.serialized f = A.success f := by
  funext n
  simp only [score,Family.success,A.execute_serialized]

theorem failed (f : FunctionFamily d) {n : ℕ} (h : ¬ Usable (w n) (d n) n) :
    score w f n = 0 := by
  have noneAt (y : Bits (d n)) : execute (w n) n y = none := by
    cases e : execute (w n) n y with
    | none => rfl
    | some Q => exact False.elim (h ((execute_iff _ _ y).mp (by rw [e]; rfl)))
  simp [score,noneAt]

/--
Repair can only increase the inversion score. Valid descriptions retain
their full answer distributions.
-/
theorem score_repair (f : FunctionFamily d) (hd : Width d)
    (hw : Polynomial id (fun n => List.replicate n true) w) :
    score w f ≤ (ofBytes d (repair d w) (admissible_repair hd hw)).success f := by
  intro n
  by_cases h : Usable (w n) (d n) n
  · simp only [score,Family.success,answers_repair hd hw n h,le_refl]
  · rw [failed f h]
    exact zero_le

/--
When the image width is uniformly computable, hardness for all printers is
equivalent to hardness for families certified to be valid.
-/
theorem printed_iff (f : FunctionFamily d) (hd : Width d) :
    PrintedHard f ↔ Hard f := by
  constructor
  · intro h A
    rw [← A.score_serialized f]
    exact h _ A.uniform
  · intro h w hw
    exact negligible_of_eventual_upper_bound (h _) (Filter.Eventually.of_forall (score_repair f hd hw))

/--
With an exact evaluator, the printer formulation is equivalent to machine
one-wayness for the same function family.
-/
theorem printed_exact {f : FunctionFamily d} (h : Evaluated f) :
    PrintedHard f ↔ IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f :=
  (printed_iff f h.width).trans (exact_iff h)

end
end OwfCommit.CanonicalCircuit
