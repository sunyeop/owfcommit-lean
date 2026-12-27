import OwfCommit.Strings.External.ReflectBase
import OwfCommit.Binding.FiniteFlagPhase
import OwfCommit.Arguments.Implementation.Rail

/-!
# Exact reflection using one computed flag

One reversible predicate evaluation, four T gates on the flag, and
the adjoint evaluation implement a sign flip. Conjugating by the
readout is valid on the entire embedded input subspace.
-/
namespace OwfCommit.LengthReflect

open ClassicalInteraction Matrix SimulatorCost
open FiniteGateSet (basis)
open FiniteFlagPhase (mark mark_exact logicalPhase logicalPhase_diagonal phaseValue
  Carries logicalPhase_intertwines)
open EdgeDephasing (selectionProjector)
open VerifierInputWalk (Steps)
open VerifierInputList (Commands)
open WordAlgorithmCalc (Fits Computes)
open WordAlgorithmJoin (digits)
open WordAlgorithmList (concatenate)
open GateStream (rawStep)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000
set_option maxRecDepth 2600

variable {p q : ℕ}

theorem square (f : Fin p → Bool) :
    logicalPhase f * logicalPhase f = 1 - (2 : ℂ) • selectionProjector f := by
  rw [logicalPhase_diagonal,Matrix.diagonal_mul_diagonal]
  ext i j : 1
  by_cases e : i = j
  · subst j
    cases h : f i <;>
      norm_num [phaseValue,selectionProjector,h,Matrix.sub_apply,Matrix.smul_apply,
        Complex.I_mul_I]
  · simp [selectionProjector,e,Matrix.sub_apply,Matrix.smul_apply]

theorem gram (w : Steps q) : (run w)ᴴ * run w = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_unitaryGroup_iff.mpr (run_unitary w))

def sign (calcWord : Steps q) (wire : Fin q) : Steps q :=
  calcWord ++ mark wire ++ mark wire ++ backward calcWord

theorem sign_clean (w : Steps q) (b : Fin q) (J : Matrix (Fin (2^q)) (Fin p) ℂ)
    (f : Fin p → Bool) (flag : Carries (run w * J) (fun i => (basis q).symm i b) f) :
    run (sign w b) * J = J * (1 - (2 : ℂ) • selectionProjector f) := by
  have h : run (mark b) * (run w * J) = (run w * J) * logicalPhase f := by
    rw [mark_exact]
    exact logicalPhase_intertwines _ _ _ flag
  calc
    _ = (run w)ᴴ * (run (mark b) * (run (mark b) * (run w * J))) := by
      simp only [sign,run_append,run_backward,Matrix.mul_assoc]
    _ = (run w)ᴴ * ((run w * J) * (logicalPhase f * logicalPhase f)) := by
      rw [h,← Matrix.mul_assoc (run (mark b)),h,Matrix.mul_assoc (run w * J)]
    _ = _ := by
      rw [square,← Matrix.mul_assoc,← Matrix.mul_assoc _ _ J,gram,Matrix.one_mul]

def program (read calcWord : Steps q) (wire : Fin q) : Steps q :=
  read ++ sign calcWord wire ++ backward read

theorem clean_program (v : Steps p) (read w : Steps q) (b : Fin q)
    (J : Matrix (Fin (2^q)) (Fin (2^p)) ℂ) (f : Fin (2^p) → Bool)
    (rot : run read * J = J * run v)
    (flag : Carries (run w * J) (fun i => (basis q).symm i b) f) :
    run (program read w b) * J =
      J * (1 - (2 : ℂ) • ((run v)ᴴ * selectionProjector f * run v)) := by
  have undo : (run read)ᴴ * J = J * (run v)ᴴ := by
    calc
      _ = (run read)ᴴ * (J * (run v * (run v)ᴴ)) := by rw [run_unitary,Matrix.mul_one]
      _ = _ := by
        rw [← Matrix.mul_assoc J,← rot,← Matrix.mul_assoc,← Matrix.mul_assoc,gram,Matrix.one_mul]
  rw [program,run_append,run_append,run_backward,Matrix.mul_assoc,Matrix.mul_assoc,rot,
    ← Matrix.mul_assoc (run (sign w b)),sign_clean w b J f flag,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,undo]
  simp only [Matrix.mul_assoc,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_one,
    Matrix.smul_mul,Matrix.mul_smul,gram]

theorem commands {X : Type} {r q : X → ℕ} {u : X → Message}
    (read w : ∀ x, Steps (q x)) (b : ∀ x, Fin (q x))
    (F : Fits r u) (V : Commands r u (fun x => (read x).map rawStep))
    (W : Commands r u (fun x => (w x).map rawStep))
    (B : Computes r u (digits fun x => (b x).val)) :
    Commands r u (fun x => (program (read x) (w x) (b x)).map rawStep) := by
  have t := GateStreamCodeCommands.one F (GateStreamCodeCommands.t (f := fun _ => false)
    F (WordAlgorithmRelease.literal F [false]) B)
  have m : Commands r u (fun x => (mark (b x)).map rawStep) := concatenate F t t
  have W' := ArgumentImplementationRail.reverse (w := w) F W
  have V' := ArgumentImplementationRail.reverse (w := read) F V
  simp only [program,sign,List.map_append]
  exact concatenate F (concatenate F V (concatenate F (concatenate F (concatenate F W m) m) W')) V'

end
end OwfCommit.LengthReflect
