import OwfCommit.Binding.PaddedFairTape
import OwfCommit.OneWayness.UniformInverter
import OwfCommit.Binding.PrefixSafe

/-! A prefix-respecting finite transducer has exactly the same measured law
after replacing the logical tape length by a computable upper bound. -/
namespace OwfCommit.PaddedExecution

open Filter FairTapeMachine PaddedFairTape PooledInverterSynthesis
open UniformInverter InverterValidExecution PublicHashKey NativeSenderOpening
open NativeCHVCompiler

open private OwfCommit.HonestTapeCost.Poly.add from OwfCommit.Trees.HonestTapeCost

noncomputable section

private theorem append_cells_cast {a b r : ℕ} (h : a+r = b)
    (x : Bits a) (z : Bits r) :
    List.ofFn ((Equiv.cast (congrArg Bits h.symm)).symm
      ((TwoPhaseCommitment.splitTape a r).symm (x,z))) = List.ofFn x ++ List.ofFn z := by
  subst b
  rw [← append_eq]
  exact append_cells x z

theorem input_suffix {a b r : ℕ} (n : ℕ) (h : a ≤ b) (y : Bits r)
    (x : Bits a) (z : Bits (b-a)) :
    inputWord n (append y ((PaddedFairTape.split h).symm (x,z))) =
      inputWord n (append y x) ++ List.ofFn z := by
  simp only [inputWord, append_cells, List.append_assoc]
  rw [show List.ofFn ((PaddedFairTape.split h).symm (x,z)) = List.ofFn x ++ List.ofFn z from
    append_cells_cast (Nat.add_sub_of_le h) x z]

variable {d w : ℕ → ℕ}

/-- Preserve the generator, physical readout and instruction order verbatim. -/
def retype (hd : Polynomial d) (C : Cover w) (Q : QuantumCode (fun n => d n + w n)) :
    QuantumCode (fun n => d n + C.size n) where
  machine := Q.machine
  mode := Q.mode
  layout := Q.layout
  inputPolynomial := OwfCommit.HonestTapeCost.Poly.add hd (cap_poly C.c C.k)

def PrefixStable (Q : QuantumCode (fun n => d n + w n)) (n : ℕ)
    (y : Bits (d n)) (x : Bits (w n)) : Prop :=
  ∀ suffix : List Bool,
    Q.machine.run n (inputWord n (append y x) ++ suffix) =
      Q.machine.run n (inputWord n (append y x))

theorem execute_eq (hd : Polynomial d) (C : Cover w) (Q : QuantumCode (fun n => d n + w n))
    (n : ℕ) (y : Bits (d n)) (x : Bits (w n)) (stable : PrefixStable Q n y x)
    (z : Bits (C.size n-w n)) :
    (retype hd C Q).execute n (append y ((PaddedFairTape.split (C.fits n)).symm (x,z))) =
      Q.execute n (append y x) := by
  simp only [QuantumCode.execute, QuantumCode.parsed, retype, input_suffix, stable _]

def physical (hd : Polynomial d) (C : Cover w) (Q : QuantumCode (fun n => d n + w n)) :
    Code backend (fun n => d n + C.size n) :=
  .call (retype hd C Q)

theorem conditional_eq (hd : Polynomial d) (C : Cover w) (Q : QuantumCode (fun n => d n + w n))
    (n : ℕ) (y : Bits (d n)) (x : Bits (w n)) (stable : PrefixStable Q n y x) :
    conditional C (physical hd C Q) n y x = Q.execute n (append y x) := by
  change ((PMF.uniformOfFintype (Bits (C.size n-w n))).bind fun z =>
    (retype hd C Q).execute n (append y ((PaddedFairTape.split (C.fits n)).symm (x,z)))) = _
  simp only [execute_eq hd C Q n y x stable, PMF.bind_const]

variable {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {J : Interpreter} {reflectionFor : ∀ u : J.Program, Reflection (I := I) (f := f) J u}
  {ideal : ∃ (cfg : CHVDiscreteCut.Parameters) (δ : ℝ), 0 < δ ∧
    CHVIdealBound.LowerBound (I := I) (f := f) cfg δ}
  {u : J.Program} {sign : Bool} {k a : ℕ}

def Stable (S : CopyPrograms I f) : Prop :=
  ∀ t, ∀ᶠ n in atTop, ∀ x : Bits n, ∀ p : Copy I f n,
    PrefixStable (S.quantum t) n (f n x) (encode I f n p)

/-- A Boolean trace check on the original selector, with no quantification
over longer inputs and no postcondition on circuit outputs. -/
def Checked (S : CopyPrograms I f) : Prop :=
  ∀ t, ∀ᶠ n in atTop, ∀ x : Bits n, ∀ p : Copy I f n,
    PrefixSafe.safe (S.quantum t).machine n
      (inputWord n (tapeInput n (f n x) (encode I f n p))) = true

theorem stable_of_checked (S : CopyPrograms I f) (h : Checked S) : Stable S := by
  intro t
  filter_upwards [h t] with n ok
  intro x p spare
  rw [append_eq]
  exact PrefixSafe.run_append _ _ _ spare (ok x p)

/-- Only genuine selectors need to terminate before observing the end of
input. Arbitrary behavior off that support is permitted. -/
def localCompilation (hd : Polynomial d) (C : Cover (width I f))
    (S : Certificate I f J reflectionFor ideal u sign k a) (stable : Stable S.programs) :
    InverterGateError.LocalCompilation I f J reflectionFor ideal
      (conditioned backend d) u sign k a where
  code t := ⟨C, physical hd C (S.programs.quantum t)⟩
  workspace := S.toRaw.workspace
  copy := S.toRaw.copy
  idealCopy := S.toRaw.idealCopy
  localBudget := S.toRaw.localBudget
  actualCopy t := by
    filter_upwards [stable t, S.programs.actualCopy t] with n safe actual
    intro x p
    rw [tapeInput, conditioned_run, conditional_eq hd C _ n _ _ (safe x p), append_eq]
    exact actual x p

def average (hd : Polynomial d) (hash : Polynomial F.input)
    (S : Certificate I f J reflectionFor ideal u sign k a) (stable : Stable S.programs) :
    AverageCode I f J reflectionFor ideal (conditioned backend d) u sign k a :=
  (localCompilation hd (Classical.choice (selector_cover I f hash)) S stable).toCopy.averageCode

end
end OwfCommit.PaddedExecution
