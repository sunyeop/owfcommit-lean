import OwfCommit.Circuits.Uniform.StandardModel

/-!
# A physical uniform circuit hypothesis

A NAND evaluator takes just the n input bits. Inverters receive only
an image and can use a unitary list generated from unary n. Both writers
are finite Turing machines with ordinary two-way tapes. The proofs give
pointwise equality of output distributions, including rejection.
-/
namespace OwfCommit.CircuitStandard

open CircuitTMReverse (Uniform Direct direct_iff)
open CircuitInverter (Sized sized_iff)
open CircuitBasis (Family)
open FairTapeMachine (Code original)
open UniformInverter (backend inputWord)
open WordAlgorithmPair (pack pair mk tail)
open WordAlgorithmCalc (Fits Computes identity)
open WordAlgorithmJoin (digits)
open WordAlgorithmGrowth (self const)
open WordAlgorithmFlush (fits_of_computes)
open CircuitSimulatorMask (extension)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 710000

variable {d : ℕ → ℕ} {f : FunctionFamily d}

/-- The evaluator's generator receives only the length of the actual
input. Its array is fed x without padding or a size tag. -/
def Evaluated (f : FunctionFamily d) : Prop :=
  ∃ F, Direct F ∧ ∀ n x, F (List.ofFn x) = List.ofFn (f n x)

def OneWay (f : FunctionFamily d) : Prop :=
  ∀ A : Circuit d, Negligible (inversionProbability f A.run)

def OWF (f : FunctionFamily d) : Prop := Evaluated f ∧ OneWay f

/--
The printer can generate `d n` in unary in polynomial time from unary `n`.
-/
def Width (d : ℕ → ℕ) : Prop := Uniform (fun n => List.replicate (d n) true)

theorem width_iff (d : ℕ → ℕ) : Width d ↔ Sized d :=
  ⟨fun h => (sized_iff d).mpr (CircuitTMReverse.Uniform.computes h),
    fun h => CircuitTMReverse.Uniform.of_computes ((sized_iff d).mp h)⟩

private theorem tagged {n : ℕ} (x : Bits n) : pack n (List.ofFn x) = inputWord n x := by
  simp [pack,inputWord,GateStream.unary,StackProgramUnary.ones]

theorem evaluated_iff (f : FunctionFamily d) : Evaluated f ↔ CircuitInverter.Evaluated f := by
  constructor
  · rintro ⟨F,h,e⟩
    let X := Σ n, Bits n
    let w := fun i : X => List.ofFn i.2
    let u := pair (fun i : X => i.1) w
    have I : Fits (fun i => (u i).length) u := self _
    have W := tail (a := fun i : X => i.1) (v := w) I
    have H := W.seq ((((direct_iff F).mp h).uniform.computes.restrict w).raise
      (fits_of_computes W I))
    obtain ⟨G,K,ok⟩ := extension (u := u) (v := fun i => F (w i)) H
    refine ⟨G,K.direct,fun n x => ?_⟩
    rw [← tagged x]
    exact (ok ⟨n,x⟩).trans (e n x)
  · rintro ⟨F,h,e⟩
    have I : Fits List.length (id : Message → Message) := self _
    let u := fun w : Message => pack w.length w
    have P : Computes List.length id u := mk I (WordAlgorithmLength.length I)
      (identity List.length id)
    have H := P.seq ((h.uniform.computes.restrict u).raise (fits_of_computes P I))
    obtain ⟨G,K,ok⟩ := extension (u := id) (v := fun w => F (u w)) H
    refine ⟨G,(direct_iff G).mpr K.direct,fun n x => ?_⟩
    have eq := ok (List.ofFn x)
    simp only [id_eq,u,List.length_ofFn,tagged] at eq
    exact eq.trans (e n x)

theorem Evaluated.width (h : Evaluated f) : Width d :=
  (width_iff d).mpr (CircuitInverterBudget.sized_of_evaluated ((evaluated_iff f).mp h))

theorem Circuit.width (A : Circuit d) : Width d := by
  obtain ⟨B,_⟩ := A.to_basis
  exact (width_iff d).mpr B.fields.1

theorem law_basis_iff (p : InverterLaw d) :
    (∃ A : Circuit d, A.run = p) ↔ ∃ B : Family d, B.run = p := by
  constructor
  · rintro ⟨A,rfl⟩
    obtain ⟨B,e,_⟩ := A.to_basis
    exact ⟨B,e⟩
  · rintro ⟨B,rfl⟩
    obtain ⟨A,e,_⟩ := of_basis B
    exact ⟨A,e⟩

/--
For every uniformly computable image width, static circuits and finite
inverters realize the same output distributions, including rejection.
-/
theorem law_iff (D : Width d) (p : InverterLaw d) :
    (∃ A : Circuit d, A.run = p) ↔ ∃ C : Code backend d, C.run = p :=
  (law_basis_iff p).trans (CircuitBasis.law_iff ((width_iff d).mp D) p)

/--
Static circuits and inverters with measurements and classical control
realize the same distributions of candidates and failures.
-/
theorem adaptive_law_iff (D : Width d) (p : InverterLaw d) :
    (∃ A : Circuit d, A.run = p) ↔
      ∃ B : CircuitAdaptiveInverter.Inverter, B.run d = p :=
  (law_basis_iff p).trans (CircuitBasis.adaptive_law_iff ((width_iff d).mp D) p)

theorem oneWay_iff (f : FunctionFamily d) : OneWay f ↔ CircuitBasis.OneWay f := by
  constructor
  · intro h B
    obtain ⟨A,e,_⟩ := of_basis B
    rw [← e]
    exact h A
  · intro h A
    obtain ⟨B,e,_⟩ := A.to_basis
    rw [← e]
    exact h B

theorem owf_iff (f : FunctionFamily d) : OWF f ↔ CircuitBasis.OWF f :=
  and_congr (evaluated_iff f) (oneWay_iff f)

theorem OWF.basis (h : OWF f) : CircuitBasis.OWF f := (owf_iff f).mp h

theorem OWF.secure (h : OWF f) : IsPostQuantumOWF (original backend d) f := h.basis.secure

/--
With exact evaluation fixed, one-wayness is equivalent in the circuit and
machine models for this function family.
-/
theorem exact_iff (h : Evaluated f) :
    OWF f ↔ IsPostQuantumOWF (original backend d) f :=
  (owf_iff f).trans (CircuitBasis.exact_iff ((evaluated_iff f).mp h))

/-- In the existential statement the original normalization may change
the function and the output length. -/
theorem existence_iff :
    (∃ (w : ℕ → ℕ) (g : FunctionFamily w), IsPostQuantumOWF (original backend w) g) ↔
    ∃ (w : ℕ → ℕ) (g : FunctionFamily w), OWF g := by
  rw [CircuitBasis.existence_iff]
  exact exists_congr fun _ => exists_congr fun g => (owf_iff g).symm

end
end OwfCommit.CircuitStandard
