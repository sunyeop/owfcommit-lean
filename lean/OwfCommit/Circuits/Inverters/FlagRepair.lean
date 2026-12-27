import OwfCommit.Circuits.Inverters.FlagPrinted

/-!
# Exact repair of malformed flagged circuit descriptions

A uniform printer replaces an invalid description with a circuit whose
success bit is always zero. The printer decides whether to repair using only
the public parameter. For each input image, this construction preserves the
complete distribution of candidates and failures.
-/
namespace OwfCommit.FlaggedInverter.Printed

open CanonicalCircuit (Usable portCheck portCheck_time portCheck_iff Evaluated)
open CircuitStandard (Width)
open UniformTuringMachine (Polynomial unary_iff computes_iff)
open CircuitBasis (publicFits)
open WordAlgorithmJoin (digits plus number)
open WordAlgorithmCalc (Computes identity)
open WordAlgorithmPair (pack pair mk)
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmPredicate (Checks iteWord)
open CircuitTMReverse (Uniform)
open FairTapeMachine (Code original)
open UniformInverter (backend)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 740000
set_option maxRecDepth 3000

variable {d : ℕ → ℕ} {w : ℕ → Message}

def test (d : ℕ → ℕ) (w : ℕ → Message) (n : ℕ) :=
  portCheck (pack (d n) (pack (n+1) (w n)))

def repair (w : ℕ → Message) (A : Flagged d) (n : ℕ) : Message :=
  if test d w n then w n else A.body.serialized n

theorem test_iff (n : ℕ) : test d w n = true ↔ Usable (w n) (d n) (n+1) :=
  portCheck_iff _ _ _

theorem generated (hd : Width d) (hw : Polynomial id (fun n => List.replicate n true) w)
    (A : Flagged d) : checked d (repair w A) := by
  constructor
  · apply (unary_iff _).mpr
    apply Uniform.of_computes
    have D : Computes id (digits id) (digits d) := Uniform.computes hd
    have W := ((unary_iff _).mp hw).computes
    have N := plus publicFits (identity _ _) (number publicFits 1)
    have Y := mk publicFits D (mk publicFits N W)
    have T := Y.seq (((computes_iff _).mp portCheck_time).restrict
      (pair d (pair (fun n => n+1) w)) |>.raise (fits_of_computes Y publicFits))
    have ok : Checks id (digits id) (fun n => test d w n = true) :=
      T.output (fun n => by simp [test,pair])
    exact iteWord publicFits ok W ((unary_iff _).mp A.body.serialized_uniform).computes
  · intro n
    unfold repair
    split
    · exact (test_iff n).mp ‹_›
    · exact usable A n

theorem same (A : Flagged d) (silent : A.run = fun _ _ => PMF.pure none) :
    law d (repair w A) = law d w := by
  funext n y
  by_cases h : test d w n = true
  · simp only [law,repair,ite_eq_left h]
  · rw [invalid (mt (test_iff n).mpr h)]
    have e : law d (repair w A) n y = law d A.body.serialized n y := by
      simp only [law,repair,ite_eq_right h]
    rw [e,serialized,silent]

theorem complete (hd : Width d) (hw : Polynomial id (fun n => List.replicate n true) w) :
    ∃ A : Flagged d, A.run = law d w ∧
      ∀ n, Usable (w n) (d n) (n+1) → A.body.serialized n = w n := by
  obtain ⟨B,h⟩ := abort hd
  have v := generated hd hw B
  refine ⟨parse d _ v,(parsed v).symm.trans (same B h),fun n hn => ?_⟩
  have e : (parse d _ v).body.serialized = repair w B :=
    CanonicalCircuit.serialized_ofBytes (admissible_body v)
  rw [e,repair,ite_eq_left ((test_iff n).mpr hn)]

/--
One polynomial-time unary printer realizes the given output distribution
for all image inputs. Its description may be malformed, in which case
execution returns `none` with probability one.
-/
def Expresses (d : ℕ → ℕ) (p : InverterLaw d) : Prop :=
  ∃ w, Polynomial id (fun n => List.replicate n true) w ∧ law d w = p

/--
With a computable image width, every such printer can be replaced by a
valid flagged family without changing any output distribution, and every
flagged family has such a printer.
-/
theorem flagged_iff (hd : Width d) (p : InverterLaw d) :
    Expresses d p ↔ ∃ A : Flagged d, A.run = p := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨A,h,_⟩ := complete hd hw
    exact ⟨A,h⟩
  · rintro ⟨A,rfl⟩
    exact ⟨A.body.serialized,A.body.serialized_uniform,serialized A⟩

/--
Arbitrary flagged printers and finite inverters realize exactly the same
distributions, including the probability of failure on each image.
-/
theorem exact_law (hd : Width d) (p : InverterLaw d) :
    Expresses d p ↔ ∃ B : Code backend d, B.run = p :=
  (flagged_iff hd p).trans (law_iff hd p)

/--
The same exact correspondence holds for adaptive measurement and classical
control.
-/
theorem adaptive (hd : Width d) (p : InverterLaw d) :
    Expresses d p ↔ ∃ B : CircuitAdaptiveInverter.Inverter, B.run d = p :=
  (flagged_iff hd p).trans (adaptive_law_iff hd p)

/--
Quantify over all polynomial-time printers. Malformed descriptions and
measurements with zero success bit both count as failed trials.
-/
def Hard (f : FunctionFamily d) : Prop :=
  ∀ w, Polynomial id (fun n => List.replicate n true) w →
    Negligible (inversionProbability f (law d w))

theorem hard_iff (f : FunctionFamily d) (hd : Width d) :
    Hard f ↔ FlaggedInverter.Hard f := by
  constructor
  · intro h A
    rw [← serialized A]
    exact h _ A.body.serialized_uniform
  · intro h w hw
    obtain ⟨A,e,_⟩ := complete hd hw
    rw [← e]
    exact h A

/--
For a fixed family with exact evaluation, this printer-based hardness
assumption is equivalent to machine one-wayness.
-/
theorem exact_iff {f : FunctionFamily d} (eval : Evaluated f) :
    Hard f ↔ IsPostQuantumOWF (original backend d) f :=
  (hard_iff f eval.width).trans (FlaggedInverter.exact_iff eval)

end
end OwfCommit.FlaggedInverter.Printed
