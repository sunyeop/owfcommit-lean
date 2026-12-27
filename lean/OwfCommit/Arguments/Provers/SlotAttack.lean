import OwfCommit.Arguments.Provers.GraphPreparation
import OwfCommit.Arguments.Provers.MixedOpening
import OwfCommit.Arguments.Provers.OffDiagonal

/-! A single collapse-binding sender chooses its graph edge before the
first message. Its private memory retains the branch's actual posterior.
The comparison with the graph preparation is local to the chosen edge. -/
namespace OwfCommit.NPSlotAttack
open ProverInstruments ArgumentReduction NativeSenderOpening ProverResponseLaw NPGenerator
open NPOpeningAttack Matrix Filter
open scoped Classical ComplexOrder MatrixOrder
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

def prior {m : ℕ} (pos : 0 < m) : PMF (Fin m) := by
  letI : NeZero m := ⟨pos.ne'⟩
  exact PMF.uniformOfFintype _

theorem prior_apply {m : ℕ} (pos : 0 < m) (e : Fin m) : (prior pos e).toReal = (m : ℝ)⁻¹ := by
  let : NeZero m := ⟨pos.ne'⟩
  simp [prior,PMF.uniformOfFintype_apply]

variable {K : ReductionModel} {R : Relation} (D : WitnessPreservingReduction K R)
  (P : BitProtocol) (U : Family R) (gens : U.Program → ℕ → Generator R)
  (width : ∀ A, ∃ C k : ℕ, ∀ n, (gens A n).width ≤ C*(n+1)^k)
  (J : Interpreter) (live : BitProtocol → ℕ → Transcript → Bool)

local notation "slot" => slots U gens D width
local notation "coin" => fun A n => prior (slots_pos U gens D width A n)
local notation "length" => fun A n => (NPCompiledRound.opening D P U gens width A n).val

/-- The sender program implements the explicit uniform mixture. At each
fixed edge, only entries for two different, verified bits are compared. -/
structure Gates where
  commit : ∀ A n, Fin (slot A n) → Circuit
  finish : ∀ A n e, Transcript → (commit A n e).Control →
    Preparation (commit A n e).memory ((length) A n).test.dim
  entries : ∀ A, ∀ᶠ n in atTop, let L := (length) A n
    ∀ e i j, P.verify n (L.test.transcript i) (L.test.bit i) (L.test.witness i) = true →
      P.verify n (L.test.transcript j) (L.test.bit j) (L.test.witness j) = true →
      L.test.bit i ≠ L.test.bit j →
      ((NPGraphPreparation.atEdge L e).apply L.round.density) i j =
        preparedDensity (commit A n e) L.test
          (restrictToTranscript (commit A n e) L.test (finish A n e)) P n (live P n) i j
  program : U.Program → J.Program
  compiled : ∀ A, ∀ᶠ n in atTop, J.circuit P (program A) n =
    NPMixedOpening.installed (commit A n) ((coin) A n) ((length) A n).test (finish A n)

variable {D P U gens width J live}

def Gates.assemble (G : Gates D P U gens width J live) (positive : ∀ n, 0 < P.rounds n) :
    NPOffDiagonal.Gates D P U gens width J live where
  commit A n := NPMixedCommit.commitCircuit (G.commit A n) ((coin) A n)
  finish A n := NPMixedOpening.mixedFinish (G.commit A n) ((coin) A n) ((length) A n).test (G.finish A n)
  entries A := by
    filter_upwards [G.entries A] with n h
    dsimp only at h ⊢
    intro i j hi hj diff
    let L := (length) A n
    change L.test.state i j = preparedDensity _ L.test
      (NPMixedOpening.guardedFinish (G.commit A n) ((coin) A n) L.test (G.finish A n)) P n (live P n) i j
    rw [NPMixedOpening.guardedPreparedDensity_eq _ _ _ _ _ _ _ (positive n),← NPGraphPreparation.atEdge_average L]
    simp only [Matrix.sum_apply,Matrix.smul_apply,prior_apply]
    exact Finset.sum_congr rfl (fun e _ => congrArg (((slot A n : ℕ) : ℝ)⁻¹ • ·) (h e i j hi hj diff))
  program := G.program
  compiled := G.compiled

end
end OwfCommit.NPSlotAttack
