import OwfCommit.OneWayness.Normalization.Compute
import OwfCommit.OneWayness.Normalization.Preserve

/-!
# A total evaluator with a uniformly computable output width

A clocked evaluator may time out or emit a word of the wrong length. Framing its raw
result in a field sized from the clock yields an evaluator that always writes a full
output. One-wayness transfers to the resulting family, and its output width can be
generated without computing the original width.
-/
namespace OwfCommit.LengthNormalization

open UniformInverter (ClassicalCode backend inputWord)
open FairTapeMachine (original WidthCode)
open StackProgramCompose (Outputs)
open NormalizationFrame (extent control family translate)
open NormalizationCompute (uniform)
open scoped ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} {f : FunctionFamily d}

abbrev Secure {d : ℕ → ℕ} (g : FunctionFamily d) :=
  IsPostQuantumOWF (original backend d) g

/-- If the family interpreted from the original code is one-way, so is the family of framed
outputs. -/
theorem secure (C : ClassicalCode d) (hf : Secure C.eval) : Secure (family C) where
  outputLength := NormalizationFrame.polynomial C.machine
  computable := by
    obtain ⟨D,eq,_⟩ := NormalizationCompute.computable C
    exact ⟨D,eq⟩
  oneWay := NormalizationPreserve.secure C.eval (family C) hf
    (fun _ _ _ => NormalizationFrame.refines C) (fun _ _ => false) (translate C)
    (uniform C) (NormalizationFrame.agrees C)

/-- A new one-way family with an executable width program and a total evaluator. Equal
outputs of the new family imply equal outputs of the original family at the same length. -/
structure Normalized (f : FunctionFamily d) where
  width : ℕ → ℕ
  g : FunctionFamily width
  code : WidthCode width
  evaluator : ClassicalCode width
  evaluates : evaluator.eval = g
  total : ∀ n x, Outputs evaluator.machine n (inputWord n x) (List.ofFn (g n x))
  secure : Secure g
  refines : ∀ n x y, g n x = g n y → f n x = f n y

/-- Every one-way family in this model admits a normalization, possibly changing the output
width. -/
theorem normalize (hf : Secure f) : Nonempty (Normalized f) := by
  obtain ⟨C,h⟩ := hf.computable
  change ClassicalCode d at C
  change C.eval = f at h
  subst f
  obtain ⟨D,eq,total⟩ := NormalizationCompute.computable C
  exact ⟨⟨extent C.machine,family C,control C.machine,D,eq,total,secure C hf,
    fun _ _ _ => NormalizationFrame.refines C⟩⟩

def normalized (hf : Secure f) : Normalized f := Classical.choice (normalize hf)

/-- The normalized evaluator halts with the prescribed bits on every input. Its width
program and the implication between output equalities hold for all lengths. -/
theorem exists_owf_with_total_evaluator (hf : Secure f) :
    ∃ e : ℕ → ℕ, ∃ g : FunctionFamily e, Secure g ∧ Nonempty (WidthCode e) ∧
      (∀ n x y, g n x = g n y → f n x = f n y) ∧
      ∃ C : ClassicalCode e, C.eval = g ∧
        ∀ n x, Outputs C.machine n (inputWord n x) (List.ofFn (g n x)) := by
  let D := normalized hf
  exact ⟨D.width,D.g,D.secure,⟨D.code⟩,D.refines,D.evaluator,D.evaluates,D.total⟩

end

end OwfCommit.LengthNormalization
