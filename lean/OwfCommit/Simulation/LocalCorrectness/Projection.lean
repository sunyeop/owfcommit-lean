import OwfCommit.Circuits.AdaptiveControl.AdaptivePathDilation
import OwfCommit.Simulation.PhysicalWorkspace

/-! Comparing the initialized columns of a physical word to the padded
path register suffices for the successful branch. Match projection is a
contraction, and embedding the private register preserves this norm. -/
namespace OwfCommit.LocalSimulation

open ClassicalInteraction Matrix RewindCircuit SimulatorCost KrausEquality
open AdaptivePath AdaptivePathDilation PhysicalWorkspace
open scoped Classical Matrix.Norms.L2Operator

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {d : ℕ} (T : Tree Bool d) (L : Layout T) (W : Program d)

/-- Keep each record's numerical index in the enlarged suffix. The first
workspace bit is reserved for the match flag at every width. -/
def paddedLayout (enough : L.bits + 1 ≤ W.bits) : Layout T where
  bits := W.bits - 1
  address := L.address.trans (Fin.castLEEmb
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show L.bits ≤ W.bits - 1 by omega)))

theorem paddedLayout_width (enough : L.bits + 1 ≤ W.bits) :
    (paddedLayout T L W enough).bits + 1 = W.bits :=
  Nat.sub_add_cancel W.positive

private def resize {p q : ℕ} (fit : p = q) (A : Rect d (d * 2^p)) : Rect d (d * 2^q) :=
  fit ▸ A

/-- The chosen path layout prefixed by its public match bit, viewed at
the declared physical width. The only transport is equality of widths. -/
def idealColumns (fit : L.bits + 1 = W.bits) : Rect d W.work :=
  resize fit (columns T L)

theorem idealColumns_padded (fit : L.bits + 1 = W.bits) :
    idealColumns T L W fit = MatchedKrausError.columns
      (Tree.padded ((pathAddress T L).trans
        (finCongr (congrArg (fun n => 2 ^ n) fit)).toEmbedding) T.product) := by
  cases W with
  | mk bits pos word =>
    change L.bits + 1 = bits at fit
    subst bits
    rfl

theorem idealColumns_gram (fit : L.bits + 1 = W.bits) (I : Instrument Bool d)
    (same : Represents T I) :
    (idealColumns T L W fit)ᴴ * idealColumns T L W fit = 1 := by
  cases W with
  | mk bits pos word =>
    change L.bits + 1 = bits at fit
    subst bits
    exact columns_isometry T L I same

private theorem project_norm (F : Rect d (d * workspace T L)) :
    ‖successColumns T L - MatchedKrausError.columns
      (MeasuredGateError.kraus d (workspace T L) (matchProjector T L * F))‖ ≤
      ‖columns T L - F‖ := by
  have proj : ‖matchProjector T L‖ ≤ 1 := by
    change ‖Matrix.diagonal (fun i => if matchFlag T L i then (1 : ℂ) else 0)‖ ≤ _
    rw [Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    split <;> simp
  rw [norm_sub_rev,projected_difference,norm_sub_rev (columns T L)]
  exact (Matrix.l2_opNorm_mul _ _).trans
    ((mul_le_mul_of_nonneg_right proj (norm_nonneg _)).trans_eq (one_mul _))

/-- Writing each path at its tagged address does not increase the
operator norm of the error in the initialized forward columns. -/
theorem projection_bound (fit : L.bits + 1 = W.bits) (h : W.Preserves) :
    ∃ addr : T.Path ↪ Fin (W.circuit h).finish.rank,
      ‖MatchedKrausError.columns (Tree.padded addr (T.selected true)) -
        MatchedKrausError.columns (matchedKraus (W.circuit h))‖ ≤
        ‖idealColumns T L W fit - (W.circuit h).forward‖ := by
  cases W with
  | mk bits pos word =>
    change L.bits + 1 = bits at fit
    subst bits
    exact ⟨pathAddress T L,project_norm T L ((Program.mk (d := d) _ pos word).circuit h).forward⟩

private theorem embedded_norm (A : Rect d W.work) : ‖W.E * A‖ = ‖A‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [pow_two,pow_two,← Matrix.l2_opNorm_conjTranspose_mul_self,
    ← Matrix.l2_opNorm_conjTranspose_mul_self,Matrix.conjTranspose_mul,
    Matrix.mul_assoc,← Matrix.mul_assoc W.Eᴴ W.E,W.gram,Matrix.one_mul]

open private OwfCommit.PhysicalGateSupport.mul_inclusion
  OwfCommit.PhysicalGateSupport.adjoint_mul from OwfCommit.Circuits.Gates.PhysicalGateSupport
open private OwfCommit.RewindCircuit.zeroEmbedding from OwfCommit.Simulation.RewindCircuit

/-- Entries in the restricted initialized columns are amplitudes of the
actual gate word on clean physical inputs. -/
theorem forward_entry (h : W.Preserves) (r : Fin W.work) (j : Fin d) :
    (W.circuit h).forward r j = run W.forward (Fin.castLE W.capacity r)
      (Fin.castLE W.capacity (finProdFinEquiv (j,(W.circuit h).zero))) := by
  let C := W.circuit h
  rw [Circuit.forward,Circuit.Z,Matrix.mul_apply,
    Finset.sum_eq_single_of_mem (finProdFinEquiv (j,C.zero)) (Finset.mem_univ _)]
  · simp only [OwfCommit.RewindCircuit.zeroEmbedding,C,ite_true,mul_one]
    change W.restricted r (finProdFinEquiv (j,C.zero)) = _
    unfold Program.restricted Program.E
    rw [← Matrix.mul_assoc,OwfCommit.PhysicalGateSupport.mul_inclusion,
      OwfCommit.PhysicalGateSupport.adjoint_mul]
    rfl
  · intro i _ ne
    simp [OwfCommit.RewindCircuit.zeroEmbedding,C] at ne ⊢
    exact fun eq => False.elim (ne eq)

/-- A comparison directly against the physical gate word only needs
its action on the embedded inputs with a clean workspace. -/
theorem physical_bound (fit : L.bits + 1 = W.bits) (h : W.Preserves) :
    ∃ addr : T.Path ↪ Fin (W.circuit h).finish.rank,
      ‖MatchedKrausError.columns (Tree.padded addr (T.selected true)) -
        MatchedKrausError.columns (matchedKraus (W.circuit h))‖ ≤
        ‖W.E * idealColumns T L W fit - run W.forward * (W.E * (W.circuit h).Z)‖ := by
  have forward : run W.forward * (W.E * (W.circuit h).Z) = W.E * (W.circuit h).forward := by
    have preserve : run W.forward * W.E = W.E * (W.circuit h).U := h
    rw [← Matrix.mul_assoc,preserve,Matrix.mul_assoc,Circuit.forward]
  rw [forward,← Matrix.mul_sub,embedded_norm]
  exact projection_bound T L W fit h

end
end OwfCommit.LocalSimulation
