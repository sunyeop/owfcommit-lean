import OwfCommit.Circuits.Inverters.FlagRepair

/-!
# Preserving malformed-input failure with a success bit

For a valid description, keep its entire distribution of `n`-bit candidates.
For an invalid description, return failure with probability one. The extra
bit makes both cases representable in a single uniformly generated flagged
family.
-/
namespace OwfCommit.FlaggedInverter.Printed

open CanonicalCircuit (Family Usable execute execute_iff portCheck_time portCheck_iff
  score allowed ofBytes admissible_repair answers_repair)
open CircuitStandard (Width)
open UniformTuringMachine (Polynomial unary_iff computes_iff)
open CircuitBasis (publicFits)
open WordAlgorithmJoin (digits)
open WordAlgorithmCalc (Computes identity)
open WordAlgorithmPair (pair mk)
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmPredicate (Checks iteWord)
open CircuitTMReverse (Uniform)
open UniformInverter (backend)
open FairTapeMachine (Code)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 3200

variable {d : ℕ → ℕ} {w : ℕ → Message} {p q : InverterLaw d}

/-- A choice computed from unary size can be made before the input is loaded. -/
theorem branch {b : ℕ → Bool} (ok : Checks id (digits id) (fun n => b n = true))
    (left : Expresses d p) (right : Expresses d q) :
    Expresses d (fun n y => if b n then p n y else q n y) := by
  obtain ⟨u,U,rfl⟩ := left
  obtain ⟨v,V,rfl⟩ := right
  refine ⟨fun n => if b n then u n else v n,
    (unary_iff _).mpr (Uniform.of_computes
      (iteWord publicFits ok ((unary_iff _).mp U).computes ((unary_iff _).mp V).computes)),?_⟩
  funext n y
  by_cases h : b n = true <;> simp [law,h]

theorem success_flag (hd : Width d) (A : Family d) :
    Expresses d (fun n y => (A.answers n y).map some) := by
  let B := A.toFrontier hd
  apply (flagged_iff hd _).mpr
  apply (standard_iff hd _).mpr
  refine ⟨B.toStandard.flagged, (B.toStandard.flagged_run B.range).trans ?_⟩
  funext n y
  exact congrArg (PMF.map some) ((B.answers_eq n y).symm.trans
    (congrFun (congrFun (A.toFrontier_answers hd) n) y))

def ordinary (d : ℕ → ℕ) (w : ℕ → Message) : InverterLaw d := fun n y =>
  match execute (w n) n y with
  | none => PMF.pure none
  | some μ => μ.map some

theorem ordinary_score (f : FunctionFamily d) (w : ℕ → Message) :
    inversionProbability f (ordinary d w) = score w f := by
  funext n
  unfold inversionProbability score
  apply congrArg (fun t : PMF Bool => t true)
  apply congrArg (PMF.bind _)
  funext x
  unfold ordinary
  cases execute (w n) n (f n x) <;> simp only [PMF.pure_map,PMF.map_comp,Function.comp_def]

/--
Represent the output of a candidate printer, including malformed-tape
failures, by a printer with a success bit.
-/
theorem ordinary_implemented (hd : Width d)
    (hw : Polynomial id (fun n => List.replicate n true) w) :
    Expresses d (ordinary d w) := by
  have D : Computes id (digits id) (digits d) := Uniform.computes hd
  have W := ((unary_iff _).mp hw).computes
  have Y := mk publicFits D (mk publicFits (identity _ _) W)
  have T := Y.seq (((computes_iff _).mp portCheck_time).restrict
    (pair d (pair id w)) |>.raise (fits_of_computes Y publicFits))
  have ok : Checks id (digits id) (fun n => allowed d w n = true) :=
    T.output (fun n => by simp [allowed,pair])
  let A := ofBytes d _ (admissible_repair hd hw)
  have s := branch ok (success_flag hd A) ((flagged_iff hd _).mpr (abort hd))
  refine Eq.mp (congrArg (Expresses d) ?_) s
  funext n y
  by_cases h : allowed d w n = true
  · have v : Usable (w n) (d n) n := (portCheck_iff _ _ _).mp h
    simp only [ordinary,answers_repair hd hw n v y,ite_eq_left h,A]
  · have no : execute (w n) n y = none := by
      cases b : execute (w n) n y with
      | none => rfl
      | some μ => exact False.elim (h ((portCheck_iff _ _ _).mpr
          ((execute_iff _ _ y).mp (by rw [b]; rfl))))
    simp only [ordinary,no,ite_eq_right h]

/--
Construct a single finite inverter for the printer. It preserves the full
distribution on each image and hence the score for every function family
with the given image width.
-/
theorem machine (hd : Width d) (hw : Polynomial id (fun n => List.replicate n true) w) :
    ∃ B : Code backend d, B.run = ordinary d w ∧
      ∀ f : FunctionFamily d, inversionProbability f B.run = score w f := by
  obtain ⟨B,e⟩ := (exact_law hd _).mp (ordinary_implemented hd hw)
  exact ⟨B,e,fun f => e.symm ▸ ordinary_score f w⟩

end
end OwfCommit.FlaggedInverter.Printed
