import OwfCommit.Binding.CompilerStopping
import OwfCommit.Trees.NativeRecordingTree

/-! The retained branch-two mass is split by a local readout. A fresh fair
    choice and a trace bound on the measured raw root block give the forced
    marginal. The history label and wire data are read one window at a time. -/
namespace OwfCommit.NativeTrialCoupling

open ClassicalInteraction CompilerTarget Matrix RecorderArgument RecorderInstrument RecorderMarginals
open RecordingCoverage HonestOpening TwoPhaseCommitment NativeRecordingTree
open SourceStopExecution SourceRootReadout
open scoped Classical ComplexOrder ENNReal

noncomputable section

variable {n C W : ℕ} {Key : Type} [Fintype Key] {hash : Key → Bits n → Message}
variable {P : Program hash C W} {M : Machines} {E : Execution M}

/-- The actual continuation draws its branch once, before the local suffix
    program. Only that branch can produce a suffix tagged with the choice. -/
structure FairBranch (P : Program hash C W) where
  suffix : Fin C → Fin P.prefixes → Key → Bool → PMF (Fin P.suffixes)
  run : ∀ i c k, P.continuation i c k = (PMF.uniformOfFintype Bool).bind (suffix i c k)
  tag : ∀ i z b, suffix i z.1 z.2.1 b z.2.2 ≠ 0 → P.phase i z = b

namespace FairBranch

variable (F : FairBranch P)

def forcedWeight (keys : PMF Key) (i : Fin C) (z : P.Path) : ℝ :=
  ((P.prefixLaw i) z.1).toReal * (keys z.2.1).toReal * (F.suffix i z.1 z.2.1 false z.2.2).toReal

omit [Fintype Key] in
theorem forcedWeight_nonneg (keys : PMF Key) (i : Fin C) (z : P.Path) : 0 ≤ F.forcedWeight keys i z := by
  unfold forcedWeight
  positivity

omit [Fintype Key] in
theorem weight_false (keys : PMF Key) (i : Fin C) (z : P.Path) (phase : P.phase i z = false) :
    P.weight keys i z = F.forcedWeight keys i z / 2 := by
  have zero : F.suffix i z.1 z.2.1 true z.2.2 = 0 := by
    by_contra h
    exact Bool.false_ne_true (phase.symm.trans (F.tag i z true h))
  have choice : P.continuation i z.1 z.2.1 z.2.2 = F.suffix i z.1 z.2.1 false z.2.2 / 2 := by
    rw [F.run, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
    simp [PMF.uniformOfFintype_apply, zero, div_eq_mul_inv, mul_comm]
  rw [Program.weight, choice, ENNReal.toReal_div, ENNReal.toReal_ofNat, forcedWeight, mul_div_assoc]

end FairBranch

def oppositeDensity (h : ReflectedHistory) : JointOperator h.dim 1 :=
  ∑ b : Bool, Matrix.vecMulVec (fun p : Fin h.dim × Fin 1 => h.opposite b p.1)
    (star (fun p : Fin h.dim × Fin 1 => h.opposite b p.1))

theorem oppositeDensity_pos (h : ReflectedHistory) : (oppositeDensity h).PosSemidef :=
  Matrix.posSemidef_sum _ fun _ _ => Matrix.posSemidef_vecMulVec_self_star _

theorem oppositeDensity_trace (h : ReflectedHistory) : (oppositeDensity h).trace.re = h.transition := by
  simp only [oppositeDensity, Matrix.trace_sum, Complex.re_sum, Matrix.trace_vecMulVec, dotProduct,
    Pi.star_apply, Fintype.sum_prod_type, Fintype.sum_unique]
  have each (b : Bool) : (∑ j, (h.opposite b j * star (h.opposite b j)).re) = ‖h.opposite b‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun _ _ => by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  rw [Fintype.sum_bool, each true, each false, ReflectedHistory.transition, add_comm]

private def oppositeOperator (h : ReflectedHistory) : Operator h.dim :=
  ∑ b : Bool, Matrix.vecMulVec (fun j => h.opposite b j) (star (fun j => h.opposite b j))

private theorem opposite_unitReference (h : ReflectedHistory) :
    oppositeDensity h = unitReference (oppositeOperator h) := by
  ext p q : 1
  simp only [oppositeDensity, oppositeOperator, unitReference, Matrix.submatrix_apply, Matrix.sum_apply,
    Matrix.vecMulVec_apply, Pi.star_apply]

private theorem measure_diagonal {d : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y]
    (read : Fin d → Y) (y : Y) (ρ : Operator d) :
    ((Quantum.measure read).branch y (unitReference ρ)).trace.re =
      ∑ j, if read j = y then (ρ j j).re else 0 := by
  let D : Operator d := Matrix.diagonal fun j => if read j = y then 1 else 0
  rw [unitReference_branch]
  change (unitReference (∑ _ : Fin 1, D * ρ * Dᴴ)).trace.re = _
  simp only [Fintype.sum_unique, unitReference, Matrix.trace, Matrix.diag, Matrix.submatrix_apply,
    Fintype.sum_prod_type, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : read j = y <;> simp [D,h]

/-- A positive projective readout has a nonzero coordinate with that label,
    in one of the two measured input-bit branches of the reflection. -/
theorem basis_support {Y : Type} [Fintype Y] [DecidableEq Y] (h : ReflectedHistory)
    (read : Fin h.dim → Y) (y : Y)
    (positive : 0 < ((Quantum.measure read).branch y (oppositeDensity h)).trace.re) :
    ∃ b j, read j = y ∧ h.opposite b j ≠ 0 := by
  by_contra absent
  rw [opposite_unitReference, measure_diagonal] at positive
  have terms (j : Fin h.dim) : (if read j = y then ((oppositeOperator h) j j).re else 0) = 0 := by
    by_cases eq : read j = y
    · have zero (b : Bool) : h.opposite b j = 0 := by
        by_contra nz
        exact absent ⟨b,j,eq,nz⟩
      simp [eq, oppositeOperator, Matrix.sum_apply, Matrix.vecMulVec_apply, zero]
    · simp [eq]
  simp [terms] at positive

abbrev Window (M : Machines) (W : ℕ) := Program.Window M W

/-- The positive block of the full coarse recorder trajectory, refined by
    the analytical witness law and the independent uniform root slot. -/
def windowBlock (E : Execution M) (v : Window M W) : JointOperator M.dim M.reference :=
  let z := v.2
  let weight := ∏ j, fineConditional E.Q E.plan E.fine M.forget z.1 j (z.2 j)
  (weight / (M.T : ℝ) / W) • ((E.plan z.1.2.1).virtual W).branch z.1.2.2 (E.Q.block z.1.1 z.1.2.1)

private theorem real_smul_pos {d r : ℕ} {ρ : JointOperator d r} (hp : ρ.PosSemidef)
    {a : ℝ} (ha : 0 ≤ a) : (a • ρ).PosSemidef := by
  change (((a : ℂ) • ρ)).PosSemidef
  exact hp.smul (Complex.nonneg_iff.mpr ⟨ha,rfl⟩)

theorem windowBlock_pos (E : Execution M) (v : Window M W) : (windowBlock E v).PosSemidef := by
  apply real_smul_pos (((E.plan v.2.1.2.1).virtual W).branch_pos _ (E.Q.block_pos _ _))
  exact div_nonneg (div_nonneg (Finset.prod_nonneg (fun j _ => fineConditional_nonneg E.Q E.plan E.fine M.forget _ _ _))
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem windowBlock_trace (E : Execution M) (v : Window M W) :
    (windowBlock E v).trace.re = E.weight v.2 / W := by
  simp only [windowBlock, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul, Execution.weight,
    decoratedWeight, WitnessDecoration.weight, liveWeight]
  ring

/-- A local gate selects part of the forced raw readout, after embedding
    the compiler's retained branch by a trace-preserving coordinate map. -/
structure PhysicalBranch {d r e : ℕ} (original : JointOperator d 1) (forced : JointOperator e r) where
  embed : Matrix (Fin e × Fin r) (Fin d × Fin 1) ℂ
  isometry : embedᴴ * embed = 1
  select : Instrument Bool e
  physical : embed * original * embedᴴ = select.branch true forced

theorem PhysicalBranch.trace_le {d r e : ℕ} {original : JointOperator d 1} {forced : JointOperator e r}
    (B : PhysicalBranch original forced) (positive : forced.PosSemidef) : original.trace.re ≤ forced.trace.re := by
  have eq := congrArg Matrix.trace B.physical
  rw [Matrix.trace_mul_cycle, B.isometry, Matrix.one_mul] at eq
  rw [eq]
  have total := B.select.sum_branch_trace forced
  rw [Fintype.sum_bool] at total
  have nonneg := (Complex.nonneg_iff.mp (B.select.branch_pos false positive).trace_nonneg).1
  have re := congrArg Complex.re total
  simp only [Complex.add_re] at re
  linarith

def history (P : Program hash C W) (i : Fin C) (z : P.Path) := (P.row i z.1 z.2.1 z.2.2).history

/-- A single classical readout of the forced window identifies its native
    compiler history. A local instrument splits each actual reflected state
    into those windows. The comparison is on individual operator branches. -/
structure LocalReadout (P : Program hash C W) (keys : PMF Key) (E : Execution M) where
  fair : FairBranch P
  measure : ∀ i z, Instrument (Window M W) (history P i z).dim
  owner : Window M W → Option (Fin C × P.Path)
  routes : ∀ i z v, P.hit i z → P.phase i z = false → 0 < fair.forcedWeight keys i z →
    0 < ((measure i z).branch v (oppositeDensity (history P i z))).trace.re →
    owner v = some (i,z) ∧ rootTrial v.2 v.1 ≠ none
  compare : ∀ i z v, owner v = some (i,z) → P.hit i z → P.phase i z = false →
    0 < fair.forcedWeight keys i z → 0 < ((measure i z).branch v (oppositeDensity (history P i z))).trace.re →
    Nonempty (PhysicalBranch (fair.forcedWeight keys i z • (measure i z).branch v (oppositeDensity (history P i z)))
      ((C : ℝ) • windowBlock E v))

namespace LocalReadout

/-- Implement the local outcome instrument by reading the raw basis labels.
    Routing is checked only at a contributing reflected coordinate. -/
def ofBasis {keys : PMF Key} (fair : FairBranch P)
    (decode : ∀ i z, Fin (history P i z).dim → Window M W)
    (owner : Window M W → Option (Fin C × P.Path))
    (wire : ∀ i z b j, P.hit i z → P.phase i z = false → 0 < fair.forcedWeight keys i z →
      (history P i z).opposite b j ≠ 0 →
      owner (decode i z j) = some (i,z) ∧ rootTrial (decode i z j).2 (decode i z j).1 ≠ none)
    (compare : ∀ i z v, owner v = some (i,z) → P.hit i z → P.phase i z = false →
      0 < fair.forcedWeight keys i z →
      0 < ((Quantum.measure (decode i z)).branch v (oppositeDensity (history P i z))).trace.re →
      Nonempty (PhysicalBranch (fair.forcedWeight keys i z •
        (Quantum.measure (decode i z)).branch v (oppositeDensity (history P i z))) ((C : ℝ) • windowBlock E v))) :
    LocalReadout P keys E where
  fair := fair
  measure i z := Quantum.measure (decode i z)
  owner := owner
  routes := by
    intro i z v hit phase forced positive
    obtain ⟨b,j,rfl,nonzero⟩ := basis_support (history P i z) (decode i z) v positive
    exact wire i z b j hit phase forced nonzero
  compare := compare

variable {keys : PMF Key} (R : LocalReadout P keys E)

def born (i : Fin C) (z : P.Path) (v : Window M W) : ℝ :=
  ((R.measure i z).branch v (oppositeDensity (history P i z))).trace.re

omit [Fintype Key] in
theorem born_nonneg (i : Fin C) (z : P.Path) (v : Window M W) : 0 ≤ R.born i z v :=
  (Complex.nonneg_iff.mp ((R.measure i z).branch_pos v (oppositeDensity_pos _)).trace_nonneg).1

omit [Fintype Key] in
theorem born_total (i : Fin C) (z : P.Path) : ∑ v, R.born i z v = (history P i z).transition := by
  unfold born
  rw [← Complex.re_sum, (R.measure i z).sum_branch_trace, oppositeDensity_trace]

def joint (u : Fin C × P.Path) (v : Window M W) : ℝ :=
  if P.hit u.1 u.2 ∧ P.phase u.1 u.2 = false then P.weight keys u.1 u.2 * R.born u.1 u.2 v else 0

omit [Fintype Key] in
theorem joint_nonneg (u : Fin C × P.Path) (v : Window M W) : 0 ≤ R.joint u v := by
  unfold joint
  split
  · exact mul_nonneg (P.weight_nonneg _ _ _) (R.born_nonneg _ _ _)
  · exact le_rfl

omit [Fintype Key] in
theorem joint_row (i : Fin C) (z : P.Path) :
    (P.block keys i z).branchMass (P.phase i z) false = ∑ v, R.joint (i,z) v := by
  rw [P.block_mass]
  by_cases live : P.hit i z ∧ P.phase i z = false <;>
    simp [joint, Program.transitionOn, live, ← Finset.mul_sum, R.born_total, history]

omit [Fintype Key] in
private theorem live_atom (i : Fin C) (z : P.Path) (v : Window M W) (positive : 0 < R.joint (i,z) v) :
    P.hit i z ∧ P.phase i z = false ∧ 0 < R.fair.forcedWeight keys i z ∧ 0 < R.born i z v := by
  by_cases live : P.hit i z ∧ P.phase i z = false
  · simp only [joint, live, R.fair.weight_false keys i z live.2] at positive
    rcases (mul_pos_iff.mp positive) with h | h
    · exact ⟨live.1,live.2,((div_pos_iff.mp h.1).resolve_right (by norm_num)).1,h.2⟩
    · exact False.elim ((R.born_nonneg i z v).not_gt h.2)
  · simp [joint, live] at positive

omit [Fintype Key] in
theorem atom_support (i : Fin C) (z : P.Path) (v : Window M W) (positive : 0 < R.joint (i,z) v) :
    R.owner v = some (i,z) ∧ rootTrial v.2 v.1 ≠ none := by
  obtain ⟨hit,phase,forced,born⟩ := R.live_atom i z v positive
  exact R.routes i z v hit phase forced born

omit [Fintype Key] in
theorem atom_le (i : Fin C) (z : P.Path) (v : Window M W) :
    R.joint (i,z) v ≤ ((C : ℝ) * E.weight v.2 / W) / 2 := by
  rcases (R.joint_nonneg (i,z) v).eq_or_lt with hz | positive
  · rw [← hz]
    exact div_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (E.weight_nonneg _)) (Nat.cast_nonneg _)) (by norm_num)
  · obtain ⟨hit,phase,forced,born⟩ := R.live_atom i z v positive
    have own := (R.atom_support i z v positive).1
    obtain ⟨B⟩ := R.compare i z v own hit phase forced born
    have h := B.trace_le (real_smul_pos (windowBlock_pos E v) (Nat.cast_nonneg _))
    simp only [Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul, windowBlock_trace] at h
    rw [joint, ite_eq_left ⟨hit,phase⟩, R.fair.weight_false keys i z phase]
    change R.fair.forcedWeight keys i z / 2 * R.born i z v ≤ _
    calc
      _ = (R.fair.forcedWeight keys i z *
          ((R.measure i z).branch v (oppositeDensity (history P i z))).trace.re) / 2 := by
        unfold LocalReadout.born
        ring
      _ ≤ ((C : ℝ) * (E.weight v.2 / W)) / 2 := div_le_div_of_nonneg_right h (by norm_num)
      _ = _ := by ring

theorem joint_column (v : Window M W) :
    (∑ u, R.joint u v) ≤ (C : ℝ) * E.weight v.2 / W := by
  have off (u : Fin C × P.Path) (h : R.owner v ≠ some u) : R.joint u v = 0 := by
    refine le_antisymm (le_of_not_gt fun p => h (R.atom_support u.1 u.2 v p).1) (R.joint_nonneg _ _)
  have one : (∑ u, R.joint u v) ≤ ((C : ℝ) * E.weight v.2 / W) / 2 := by
    cases own : R.owner v with
    | none => simp only [off _ (by simp [own]), Finset.sum_const_zero]; positivity [E.weight_nonneg v.2]
    | some u =>
      rw [Finset.sum_eq_single u]
      · exact R.atom_le u.1 u.2 v
      · intro t _ ht
        exact off t (by simp [own, Ne.symm ht])
      · simp
  calc
    _ ≤ ((C : ℝ) * E.weight v.2 / W) / 2 := one
    _ ≤ _ := div_le_self (by positivity [E.weight_nonneg v.2]) (by norm_num)

end LocalReadout

/-- The actual retained list is the sequence of successful coarse slots
    before the selected root stop, in chronological order. -/
def priorWords (v : Window M W) : List Message :=
  (History.candidates v.1.val (atPrefixRecord W v.1 v.2.1.2.2.2).1).map M.wire

theorem priorWords_length_le (v : Window M W) : (priorWords v).length ≤ W := by
  unfold priorWords
  rw [List.length_map]
  exact (History.candidates_length_le _ _).trans v.1.isLt.le

theorem priorWords_mem (v : Window M W) (j : Fin W) (before : j < v.1) (a : Fin M.labels)
    (read : rootTrial v.2 j = some a) : M.wire a ∈ priorWords v := by
  apply List.mem_map.mpr
  refine ⟨a,(RecorderFirstOccurrence.mem_candidates_iff _ _ _).mpr ⟨j.castLT before,?_⟩,rfl⟩
  rw [RecorderFirstOccurrence.atPrefixRecord_earlier]
  exact read

def castWord {m n : ℕ} (width : m = n) (word : Bits m) : Bits n :=
  fun j => word (Fin.cast width.symm j)

theorem castWord_serialized {m n : ℕ} (width : m = n) (word : Bits m) :
    List.ofFn (castWord width word) = List.ofFn word := by cases width; rfl

variable [NeZero W]

/-- Parsed key and digest, and the compiler's saved list, are local reads
    of the same routed window. The terminal string and collision test are
    derived from the serialized branch-two verifier. -/
structure Wires {keys : PMF Key} (R : LocalReadout P keys E) {F : Family M} (D : Terminal F E W) where
  width : F.input + 1 = n
  key : Key → Bits F.setup.keyWidth
  hashWire : ∀ k x, hash k x = F.primitives.targetHash (List.ofFn (key k)) (List.ofFn x)
  header : ∀ i z v, R.owner v = some (i,z) →
    let ω := v.2.1.2.2.1
    let raw := D.raw ω (v.2.2 v.1)
    ∃ h : CopySetup.Header F.input F.setup.keyWidth,
      F.setup.parseHeader (r₁ := F.firstRounds) raw.transcript = some h ∧
      h.key = key z.2.1 ∧ h.hash = (P.row i z.1 z.2.1 z.2.2).digest
  saved : ∀ i z v, R.owner v = some (i,z) → ∀ l,
    P.list i z.1 l = ((priorWords v)[l.val]?).bind (InteractiveHashing.decodeBits n)

private theorem checked_terminal {F : Family M} (D : Terminal F E W) (v : Window M W)
    (positive : 0 < E.weight v.2) (a : Fin M.labels) (read : rootTrial v.2 v.1 = some a) :
    let ω := v.2.1.2.2.1
    let raw := D.raw ω (v.2.2 v.1)
    ∃ opening : Checked F ω raw.transcript raw.bit raw.answer, M.wire a = List.ofFn opening.σ := by
  obtain ⟨same,live⟩ := RecorderFirstOccurrence.decorated_terminal_support E.Q E.plan W E.fine M.forget E.refines
    v.2 v.1 positive
  have accepted := same.trans read
  cases hx : v.2.2 v.1 with
  | none => simp [Machines.forget, hx] at accepted
  | some x =>
    have value : M.string x = a := by simpa [Machines.forget, hx] using accepted
    subst a
    obtain ⟨opening,_,_,serialized,_⟩ := D.measured v.2 v.1 x hx live
    rw [← hx]
    exact ⟨opening,serialized⟩

namespace Wires

variable {keys : PMF Key} {R : LocalReadout P keys E} {F : Family M} {D : Terminal F E W}

omit [Fintype Key] [NeZero W] in
private theorem weight_positive (i : Fin C) (z : P.Path) (v : Window M W)
    (positive : 0 < R.joint (i,z) v) : 0 < E.weight v.2 := by
  have h := positive.trans_le (R.atom_le i z v)
  by_contra notpos
  have zero := le_antisymm (le_of_not_gt notpos) (E.weight_nonneg v.2)
  simp [zero] at h

omit [Fintype Key] in
theorem reads (S : Wires R D) (i : Fin C) (z : P.Path) (v : Window M W) (positive : 0 < R.joint (i,z) v) :
    ∃ a x, rootTrial v.2 v.1 = some a ∧ M.wire a = List.ofFn x ∧
      hash z.2.1 x = (P.row i z.1 z.2.1 z.2.2).digest := by
  obtain ⟨owner,accept⟩ := R.atom_support i z v positive
  obtain ⟨a,read⟩ := Option.ne_none_iff_exists'.mp accept
  obtain ⟨opening,serialized⟩ := checked_terminal D v (weight_positive i z v positive) a read
  obtain ⟨header,parsed,key,digest⟩ := S.header i z v owner
  obtain ⟨⟨first,recorded,_⟩,_⟩ := F.setup.decoded_branch2 (F.code v.2.1.2.2.1) opening.verified
  obtain ⟨h,parse,_,_,_,_,_,checkedHash⟩ := F.setup.recordedFirst_fields (F.code v.2.1.2.2.1) recorded
  have same : h = header := Option.some.inj (parse.symm.trans parsed)
  subst h
  refine ⟨a,castWord S.width opening.σ,read,serialized.trans (castWord_serialized _ _).symm,?_⟩
  rw [S.hashWire, castWord_serialized, ← key, checkedHash, digest]

omit [Fintype Key] in
theorem list (S : Wires R D) (i : Fin C) (z : P.Path) (v : Window M W) (positive : 0 < R.joint (i,z) v)
    (j : Fin W) (before : j < v.1) (a : Fin M.labels) (read : rootTrial v.2 j = some a) :
    ∃ l x, P.list i z.1 l = some x ∧ M.wire a = List.ofFn x := by
  obtain ⟨opening,word⟩ := checked_terminal D (j,v.2) (weight_positive i z v positive) a read
  obtain ⟨k,inside,get⟩ := List.mem_iff_getElem.mp (priorWords_mem v j before a read)
  let l : Fin W := ⟨k,inside.trans_le (priorWords_length_le v)⟩
  let x : Bits n := castWord S.width opening.σ
  have serialized : M.wire a = List.ofFn x := word.trans (castWord_serialized _ _).symm
  have readWord : (priorWords v)[l.val]? = some (M.wire a) := by
    exact List.getElem?_eq_some_iff.mpr ⟨inside,get⟩
  refine ⟨l,x,?_,serialized⟩
  rw [S.saved i z v (R.atom_support i z v positive).1, readWord, serialized]
  exact InteractiveHashing.decodeBits_ofFn x

def coupling (S : Wires R D) : Program.TrialCoupling P keys E where
  joint := R.joint
  positive := R.joint_nonneg
  reflected := R.joint_row
  forced := R.joint_column
  reads := S.reads
  list := S.list

end Wires

structure Realization (P : Program hash C W) (keys : PMF Key) {F : Family M} (D : Terminal F E W) where
  localReadout : LocalReadout P keys E
  wires : Wires localReadout D

def Realization.coupling {keys : PMF Key} {F : Family M} {D : Terminal F E W}
    (R : Realization P keys D) : Program.TrialCoupling P keys E := R.wires.coupling

end
end OwfCommit.NativeTrialCoupling
