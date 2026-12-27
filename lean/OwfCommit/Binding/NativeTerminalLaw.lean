import OwfCommit.Binding.NativeTerminalTrial

/-! The single-stop comparison follows from the exact staged law of the
deterministic stopped history readout. -/
namespace OwfCommit.NativeTerminalTrial

open ClassicalInteraction CompilerTarget RecorderArgument RecorderInstrument
open RecorderMarginals NativeRecordingTree HonestOpening TwoPhaseCommitment Matrix
open scoped Classical ComplexOrder ENNReal

noncomputable section

variable {M : Machines} {E : Execution M} {W : ℕ} [NeZero W]

theorem weight_total (E : Execution M) : (∑ v : Outcome M W, weight E v) = 1 := by
  calc
    _ = (∑ t : Fin M.T, ∑ c : M.Label, (E.Q.block t c).trace.re) / (M.T : ℝ) := by
      simp only [weight, Finset.sum_div, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [block, ← Finset.sum_div, ← Complex.re_sum, Instrument.sum_branch_trace]
    _ = 1 := by
      rw [← RecorderRepairCost.decorated_total E.Q E.plan W E.fine M.forget]
      exact E.weight_total W

/-- The physical checkpoint and terminal measurements, before any
retention decision by the compiler. -/
def terminalLaw (E : Execution M) : PMF (Outcome M W) :=
  PMF.ofFintype (fun v => ENNReal.ofReal (weight E v)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ => weight_nonneg E v), weight_total, ENNReal.ofReal_one])

private theorem map_terminal_apply {U : Type} [DecidableEq U]
    (E : Execution M) (read : Outcome M W → U) (u : U) :
    ((terminalLaw E).map read u).toReal = ∑ v, if read v = u then weight E v else 0 := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro v _
    by_cases eq : read v = u
    · simp [eq, terminalLaw, PMF.ofFintype_apply, ENNReal.toReal_ofReal (weight_nonneg E v)]
    · simp [eq, Ne.symm eq]
  · intro v _
    split
    · exact (terminalLaw E).apply_ne_top v
    · simp

variable {n C : ℕ} {Key : Type} [Fintype Key] {hash : Key → Bits n → Message}
  {P : Program hash C W} {keys : PMF Key} {F : Family M} {D : Terminal F E W}

abbrev PreKey (P : Program hash C W) := Fin C × Fin P.prefixes × Key

/-- The copy and prefix are sampled before the independently drawn key. -/
def preKey (P : Program hash C W) (keys : PMF Key) [NeZero C] : PMF (PreKey P) :=
  (PMF.uniformOfFintype (Fin C)).bind fun i =>
    (P.prefixLaw i).bind fun p => keys.map fun k => (i,p,k)

omit [NeZero W] in
private theorem preKey_apply (P : Program hash C W) (keys : PMF Key) [NeZero C]
    (u : PreKey P) : preKey P keys u = (C : ℝ≥0∞)⁻¹ * P.prefixLaw u.1 u.2.1 * keys u.2.2 := by
  rcases u with ⟨i,p,k⟩
  simp [preKey, PMF.bind_apply, PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply,
    Prod.mk.injEq, mul_ite, mul_zero, mul_assoc, ite_and]

omit [NeZero W] [Fintype Key] in
private theorem transition_nonneg (P : Program hash C W) (i : Fin C) (z : P.Path) :
    0 ≤ (NativeTrialCoupling.history P i z).transition := by
  unfold NativeTrialCoupling.history ReflectedHistory.transition
  positivity

omit [NeZero W] [Fintype Key] in
private theorem transition_le_one (P : Program hash C W) (i : Fin C) (z : P.Path) :
    (NativeTrialCoupling.history P i z).transition ≤ 1 := by
  let row := P.row i z.1 z.2.1 z.2.2
  exact (row.vector_bounds P.dummy).1.trans ((row.vector_bounds P.dummy).2.trans row.normalized)

private def reflected (P : Program hash C W) (i : Fin C) (z : P.Path) : PMF Bool :=
  let mass := (NativeTrialCoupling.history P i z).transition
  PMF.ofFintype (fun b => if b then ENNReal.ofReal mass else ENNReal.ofReal (1-mass)) (by
    rw [Fintype.sum_bool]
    simp only [Bool.false_eq_true, ite_false, ite_true]
    rw [add_comm, ← ENNReal.ofReal_add (sub_nonneg.mpr (transition_le_one P i z)) (transition_nonneg P i z),
      sub_add_cancel, ENNReal.ofReal_one])

/-- Run the forced phase-two suffix and read the compiler history on a
successful reflected measurement. The saved-list rule is applied later. -/
def continuationLaw (fair : NativeTrialCoupling.FairBranch P) (u : PreKey P) :
    PMF (Option (Fin C × P.Path)) :=
  (fair.suffix u.1 u.2.1 u.2.2 false).bind fun j =>
    (reflected P u.1 (u.2.1,u.2.2,j)).map fun b =>
      if b then some (u.1,u.2.1,u.2.2,j) else none

omit [NeZero W] [Fintype Key] in
theorem continuation_apply (fair : NativeTrialCoupling.FairBranch P) (a : PreKey P)
    (i : Fin C) (z : P.Path) :
    continuationLaw fair a (some (i,z)) = if a = (i,z.1,z.2.1) then
      fair.suffix i z.1 z.2.1 false z.2.2 * ENNReal.ofReal (NativeTrialCoupling.history P i z).transition
      else 0 := by
  rcases a with ⟨ai,ap,ak⟩
  rcases z with ⟨p,k,j⟩
  have read (l : Fin P.suffixes) :
      ((reflected P ai (ap,ak,l)).map fun b => if b then some (ai,ap,ak,l) else none)
        (some (i,p,k,j)) = if (ai,ap,ak,l) = (i,p,k,j) then
          ENNReal.ofReal (NativeTrialCoupling.history P ai (ap,ak,l)).transition else 0 := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    simp [reflected, PMF.ofFintype_apply, eq_comm]
  simp only [continuationLaw, PMF.bind_apply, tsum_fintype, read, Prod.mk.injEq]
  by_cases hi : ai = i <;> by_cases hp : ap = p <;> by_cases hk : ak = k <;>
    simp [hi, hp, hk, mul_ite]

omit [NeZero W] in
theorem reflected_fiber [NeZero C] (fair : NativeTrialCoupling.FairBranch P)
    (keys : PMF Key) (i : Fin C) (z : P.Path) :
    ((preKey P keys).bind (continuationLaw fair) (some (i,z))).toReal =
      fair.forcedWeight keys i z * (NativeTrialCoupling.history P i z).transition / (C : ℝ) := by
  rw [PMF.bind_apply, tsum_fintype]
  simp only [continuation_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [preKey_apply]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (transition_nonneg P _ _), NativeTrialCoupling.FairBranch.forcedWeight]
  ring

/-- The shared recorder runs on the same independent pre-key draw as the
compiler. At a fixed draw, its deterministic history read has the law of the
force-two continuation and its measured reflection. -/
structure StagedCut [NeZero C] (fair : NativeTrialCoupling.FairBranch P)
    (keys : PMF Key) (read : Outcome M W → Option (Fin C × P.Path)) where
  run : PreKey P → PMF (Outcome M W)
  physical : terminalLaw E = (preKey P keys).bind run
  continuation : ∀ a, preKey P keys a ≠ 0 → (run a).map read = continuationLaw fair a

omit [Fintype Key] in
theorem StagedCut.readout [NeZero C] {fair : NativeTrialCoupling.FairBranch P}
    {read : Outcome M W → Option (Fin C × P.Path)} (S : StagedCut (E := E) fair keys read) :
    (terminalLaw E).map read = (preKey P keys).bind (continuationLaw fair) := by
  rw [S.physical, PMF.map_bind]
  ext u
  simp only [PMF.bind_apply]
  apply tsum_congr
  intro a
  by_cases supported : preKey P keys a = 0
  · simp [supported]
  · rw [S.continuation a supported]

theorem StagedCut.forced [NeZero C] {fair : NativeTrialCoupling.FairBranch P}
    {read : Outcome M W → Option (Fin C × P.Path)} (S : StagedCut (E := E) fair keys read)
    (i : Fin C) (z : P.Path) :
    fair.forcedWeight keys i z * (NativeTrialCoupling.history P i z).transition =
      (C : ℝ) * ∑ v : Outcome M W, if read v = some (i,z) then weight E v else 0 := by
  have atoms := congrArg (fun p : PMF (Option (Fin C × P.Path)) => (p (some (i,z))).toReal) S.readout
  change ((terminalLaw E).map read (some (i,z))).toReal = _ at atoms
  rw [map_terminal_apply, reflected_fiber fair keys i z] at atoms
  rw [atoms, mul_comm (C : ℝ), div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne C))]

/-- The wire conditions for a direct terminal comparison. The numerical
fiber comparison follows by executing the pre-key and continuation stages. -/
def Comparison.ofStaged [NeZero C] (fair : NativeTrialCoupling.FairBranch P)
    (read : Outcome M W → Option (Fin C × P.Path)) (stage : StagedCut (E := E) fair keys read)
    (width : F.input + 1 = n) (key : Bits F.setup.keyWidth → Key)
    (hashWire : ∀ raw x, hash (key raw) x = F.primitives.targetHash (List.ofFn raw) (List.ofFn x))
    (header : ∀ v (u : Fin C × P.Path), 0 < weight E v → read v = some u →
      ∃ x : Fin M.witnesses, v.2.2.2.2.2.2 = some x ∧
        ∃ head : CopySetup.Header F.input F.setup.keyWidth,
          F.setup.parseHeader (r₁ := F.firstRounds) (D.raw v.2.2.1 (some x)).transcript = some head ∧
          key head.key = u.2.2.1 ∧ head.hash = (P.row u.1 u.2.1 u.2.2.1 u.2.2.2).digest)
    (saved : ∀ v (u : Fin C × P.Path), 0 < weight E v → read v = some u → ∀ l,
      P.list u.1 u.2.1 l = ((savedWords v)[l.val]?).bind (InteractiveHashing.decodeBits n)) :
    Comparison P keys D where
  fair := fair
  read := read
  width := width
  key := key
  hashWire := hashWire
  header := header
  saved := saved
  forced i z _ := stage.forced i z

end
end OwfCommit.NativeTerminalTrial
