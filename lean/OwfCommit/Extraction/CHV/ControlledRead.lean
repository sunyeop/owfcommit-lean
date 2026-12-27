import OwfCommit.Extraction.CHV.TerminalGate
import OwfCommit.Recording.Estimates.OperationalSourceEstimate

/-! One physical terminal read across the CHV histories. The prefix has
a separate abort coordinate. The read preserves that coordinate and acts
blockwise on the coherent input, without computing history probabilities
or selecting a history by inspecting the input state. -/
namespace OwfCommit.CHVControlledRead

open NativeSourceInversion TerminalWitness CHVTerminalGate
open scoped Classical ENNReal
noncomputable section

open private OwfCommit.HeavyWitnessInstrument.option_pmf_ext from OwfCommit.Recording.HeavySources.WitnessInstrument

variable {Y : Type} (D : DecodedFamily Y)

abbrev Input := Option (Σ j : Fin D.terminal.count, Fin (D.terminal.branch j).inputs)
abbrev Output := Option (Σ j : Fin D.terminal.count, Path (D.terminal.branch j))

private def piece (j : Fin D.terminal.count) : State (Input D) →ₗ[ℂ] State (Fin (D.terminal.branch j).inputs) where
  toFun ψ := WithLp.toLp 2 (fun i => ψ (some ⟨j,i⟩))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def blocks : State (Input D) →ₗ[ℂ] State (Output D) where
  toFun ψ := WithLp.toLp 2 (fun
    | none => ψ none
    | some ⟨j,p⟩ => gate (D.terminal.branch j) (piece D j ψ) p)
  map_add' x y := by
    ext s
    cases s with
    | none => rfl
    | some s =>
      rcases s with ⟨j,p⟩
      exact congrArg (fun v => v p) ((gate (D.terminal.branch j)).map_add (piece D j x) (piece D j y))
  map_smul' c x := by
    ext s
    cases s with
    | none => rfl
    | some s =>
      rcases s with ⟨j,p⟩
      exact congrArg (fun v => v p) ((gate (D.terminal.branch j)).map_smul c (piece D j x))

private theorem blocks_norm (ψ : State (Input D)) : ‖blocks D ψ‖^2 = ‖ψ‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fintype.sum_option,Fintype.sum_option,
    Fintype.sum_sigma,Fintype.sum_sigma]
  apply congrArg₂ (· + ·) rfl
  apply Finset.sum_congr rfl
  intro j _
  change (∑ p, ‖gate (D.terminal.branch j) (piece D j ψ) p‖^2) = ∑ i, ‖piece D j ψ i‖^2
  rw [← EuclideanSpace.norm_sq_eq,← EuclideanSpace.norm_sq_eq,LinearIsometry.norm_map]

def controlled : State (Input D) →ₗᵢ[ℂ] State (Output D) where
  toLinearMap := blocks D
  norm_map' ψ := by nlinarith [blocks_norm D ψ,norm_nonneg (blocks D ψ),norm_nonneg ψ]

private def interpret : Output D → Option Y
  | none => none
  | some ⟨j,p⟩ => (decode (D.terminal.branch j) p).map (D.decode j)

def run (ψ : State (Input D)) : PMF (Option Y) :=
  CHVTerminalRead.basis (controlled D ψ) (interpret D)

section Prepared

/-- The live components reproduce the terminal states up to a branch
phase. The abort amplitude is unrestricted except for normalization. -/
structure Prepared where
  state : State (Input D)
  normalized : ‖state‖ = 1
  scale : Fin D.terminal.count → ℂ
  weight : ∀ j, ‖scale j‖^2 = (D.terminal.branch j).weight
  live : ∀ j i, state (some ⟨j,i⟩) = scale j * (D.terminal.branch j).state i

private theorem scaled (P : Prepared D) (j : Fin D.terminal.count) :
    piece D j P.state = P.scale j • (D.terminal.branch j).state := by
  ext i
  exact P.live j i

private theorem block_apply (P : Prepared D) (j : Fin D.terminal.count) (p : Path (D.terminal.branch j)) :
    controlled D P.state (some ⟨j,p⟩) = P.scale j * gate (D.terminal.branch j) (D.terminal.branch j).state p := by
  change gate (D.terminal.branch j) (piece D j P.state) p = _
  rw [scaled,LinearIsometry.map_smul]
  rfl

private theorem branch_mass (P : Prepared D) (j : Fin D.terminal.count) (y : Y) :
    (∑ p, if interpret D (some ⟨j,p⟩) = some y then ‖controlled D P.state (some ⟨j,p⟩)‖^2 else 0) =
      (D.terminal.branch j).weight * ∑ w, if D.decode j w = y then returned (D.terminal.branch j) w else 0 := by
  let b := D.terminal.branch j
  let mass := fun p : Path b => ‖gate b b.state p‖^2
  have expand (w : Fin b.witnesses) : returned b w = ∑ p, if decode b p = some w then mass p else 0 := by
    calc
      returned b w = eventMass (fun p => decode b p = some w) (gate b b.state) :=
        (CHVTerminalGate.gate_mass b b.state w).symm
      _ = _ := Finset.sum_congr rfl fun p _ => by by_cases h : decode b p = some w <;> simp [h,mass]
  simp_rw [block_apply D P, norm_mul,mul_pow,P.weight]
  have factor (c : Prop) [Decidable c] (x z : ℝ) : (if c then x*z else 0) = x*(if c then z else 0) := by
    by_cases h : c <;> simp [h]
  simp_rw [factor]
  rw [← Finset.mul_sum]
  apply congrArg (b.weight * ·)
  change (∑ p, if interpret D (some ⟨j,p⟩) = some y then mass p else 0) = ∑ w, if D.decode j w = y then returned b w else 0
  simp_rw [expand]
  calc
    _ = ∑ p : Path b, ∑ w : Fin b.witnesses,
          if decode b p = some w ∧ D.decode j w = y then mass p else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      cases h : decode b p with
      | none => simp [interpret,b] at h ⊢; simp [h]
      | some w =>
        rw [Finset.sum_eq_single w]
        · simp only [interpret,show decode (D.terminal.branch j) p = some w from h,Option.map_some,Option.some.injEq,true_and]
        · intro w' _ hw
          simp [Ne.symm hw]
        · simp
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro w _
      by_cases hw : D.decode j w = y <;> simp [hw]

theorem run_eq [Fintype Y] (P : Prepared D) : run D P.state = CHVTerminalRead.execute D := by
  apply OwfCommit.HeavyWitnessInstrument.option_pmf_ext
  intro y
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [CHVTerminalRead.execute_atom]
  have atom := CHVTerminalRead.basis_atom (controlled D P.state) (interpret D) y
  rw [LinearIsometry.norm_map,P.normalized,one_pow,one_mul] at atom
  rw [run,atom]
  unfold eventMass DecodedFamily.mass
  rw [Fintype.sum_option,Fintype.sum_sigma]
  simp only [interpret,reduceCtorEq,ite_false,zero_add]
  apply Finset.sum_congr rfl
  intro j _
  rw [← branch_mass D P j y]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : interpret D (some ⟨j,p⟩) = some y <;> simp only [interpret] at h <;> simp [interpret,h]

end Prepared

end
end OwfCommit.CHVControlledRead
