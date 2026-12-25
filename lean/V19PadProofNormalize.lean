import V19PadProofCompute
import V19PadProofPreserve

/-! Normalize any one-way family of the original machine model. The transformed evaluator always returns the right number of bits, and its output width has a finite polynomial controller. -/
namespace OwfCommit.V19PadProofNormalize

open V19UniformInverter (ClassicalCode backend inputWord)
open V19FairTapeMachine (original WidthCode)
open V19StackProofCompose (Outputs)
open V19PadProofFrame (extent control family translate)
open V19PadProofCompute (uniform)
open scoped ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} {f : FunctionFamily d}

abbrev Secure {d : ℕ → ℕ} (g : FunctionFamily d) :=
  IsPostQuantumOWF (original backend d) g

theorem secure (C : ClassicalCode d) (hf : Secure C.eval) : Secure (family C) where
  outputLength := V19PadProofFrame.polynomial C.machine
  computable := by
    obtain ⟨D,eq,_⟩ := V19PadProofCompute.computable C
    exact ⟨D,eq⟩
  oneWay := V19PadProofPreserve.secure C.eval (family C) hf
    (fun _ _ _ => V19PadProofFrame.refines C) (fun _ _ => false) (translate C)
    (uniform C) (V19PadProofFrame.agrees C)

/-- The new family can have a different range. Its evaluation is total and
every fiber is contained in one fiber of the original family. -/
structure Normalized (f : FunctionFamily d) where
  width : ℕ → ℕ
  g : FunctionFamily width
  code : WidthCode width
  evaluator : ClassicalCode width
  evaluates : evaluator.eval = g
  total : ∀ n x, Outputs evaluator.machine n (inputWord n x) (List.ofFn (g n x))
  secure : Secure g
  refines : ∀ n x y, g n x = g n y → f n x = f n y

theorem normalize (hf : Secure f) : Nonempty (Normalized f) := by
  obtain ⟨C,h⟩ := hf.computable
  change ClassicalCode d at C
  change C.eval = f at h
  subst f
  obtain ⟨D,eq,total⟩ := V19PadProofCompute.computable C
  exact ⟨⟨extent C.machine,family C,control C.machine,D,eq,total,secure C hf,
    fun _ _ _ => V19PadProofFrame.refines C⟩⟩

def normalized (hf : Secure f) : Normalized f := Classical.choice (normalize hf)

theorem exists_total (hf : Secure f) :
    ∃ e : ℕ → ℕ, ∃ g : FunctionFamily e, Secure g ∧ Nonempty (WidthCode e) ∧
      (∀ n x y, g n x = g n y → f n x = f n y) ∧
      ∃ C : ClassicalCode e, C.eval = g ∧
        ∀ n x, Outputs C.machine n (inputWord n x) (List.ofFn (g n x)) := by
  let D := normalized hf
  exact ⟨D.width,D.g,D.secure,⟨D.code⟩,D.refines,D.evaluator,D.evaluates,D.total⟩

end

end OwfCommit.V19PadProofNormalize
