import OwfCommit.Simulation.RewindFlags
import OwfCommit.Circuits.Gates.QubitSubspace

/-! A logical basis coordinate keeps its binary address and carries two
additional flags. The width and exact phases are independent of the complexity
of preparing the flags, which is charged to a separately supplied word. -/
namespace OwfCommit.FlagRegister

open Matrix RewindCircuit SimulatorCost FiniteGateSet FiniteFlagPhase

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.PermutationTapeMachine.binary_succ from OwfCommit.Arguments.Permutations.PermutationTapeMachine

def matchBit (q : ℕ) : Fin (q+2) := 0

def zeroBit (q : ℕ) : Fin (q+2) := (0 : Fin (q+1)).succ

private def taggedBits {w q : ℕ} (fit : w ≤ 2^q) (matchFlag workspaceZero : Fin w → Bool)
    (j : Fin w) : Bits (q+2) :=
  Fin.cons (matchFlag j) (Fin.cons (workspaceZero j) ((basis q).symm (Fin.castLEEmb fit j)))

/-- Prepend two flag bits to the unchanged binary address. -/
def tagged {w q : ℕ} (fit : w ≤ 2^q) (matchFlag workspaceZero : Fin w → Bool) :
    Fin w ↪ Fin (2^(q+2)) where
  toFun j := basis (q+2) (taggedBits fit matchFlag workspaceZero j)
  inj' := by
    intro i j h
    have same := (basis (q+2)).injective h
    have payload := congrArg (fun x : Bits (q+2) => basis q (Fin.tail (Fin.tail x))) same
    exact (Fin.castLEEmb fit).injective (by
      simpa only [taggedBits, Fin.tail_cons, Equiv.apply_symm_apply] using payload)

@[simp] theorem match_label {w q : ℕ} (fit : w ≤ 2^q) (m z : Fin w → Bool) (j : Fin w) :
    (basis (q+2)).symm (tagged fit m z j) (matchBit q) = m j := by
  simp only [tagged, Function.Embedding.coeFn_mk, Equiv.symm_apply_apply, taggedBits, matchBit, Fin.cons_zero]

@[simp] theorem zero_label {w q : ℕ} (fit : w ≤ 2^q) (m z : Fin w → Bool) (j : Fin w) :
    (basis (q+2)).symm (tagged fit m z j) (zeroBit q) = z j := by
  simp only [tagged, Function.Embedding.coeFn_mk, Equiv.symm_apply_apply, taggedBits, zeroBit,
    Fin.cons_succ, Fin.cons_zero]

@[simp] theorem payload {w q : ℕ} (fit : w ≤ 2^q) (m z : Fin w → Bool) (j : Fin w) :
    basis q (Fin.tail (Fin.tail ((basis (q+2)).symm (tagged fit m z j)))) = Fin.castLEEmb fit j := by
  simp only [tagged, Function.Embedding.coeFn_mk, Equiv.symm_apply_apply, taggedBits,
    Fin.tail_cons, Equiv.apply_symm_apply]

private theorem leading_zero {q : ℕ} (word : Bits q) :
    (basis (q+1) (Fin.cons false word)).val = (basis q word).val := by
  simp only [NPFastBinary.binary_eq, OwfCommit.PermutationTapeMachine.binary_succ,
    Fin.cons_zero, Fin.tail_cons, Bool.false_eq_true, ite_false, Nat.mul_zero, Nat.add_zero]

theorem expandedFit {w q : ℕ} (fit : w ≤ 2^q) : w ≤ 2^(q+2) :=
  fit.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))

/-- With both flags blank, the numeric basis address is unchanged. -/
theorem tagged_blank {w q : ℕ} (fit : w ≤ 2^q) :
    tagged fit (fun _ => false) (fun _ => false) = Fin.castLEEmb (expandedFit fit) := by
  ext j
  change (basis (q+2) (Fin.cons false (Fin.cons false ((basis q).symm (Fin.castLEEmb fit j))))).val = j.val
  rw [leading_zero, leading_zero, Equiv.apply_symm_apply]
  rfl

noncomputable section
open private OwfCommit.ProverResponseLaw.insert_isometry from OwfCommit.Arguments.Graph.ProverResponseLaw

variable {d q : ℕ} (C : Circuit d) (fit : d*C.workspace ≤ 2^q)

def encoding : Fin (d*C.workspace) ↪ Fin (2^(q+2)) := tagged fit C.matchFlag (RewindFlags.zeroSelector C)

def inclusion : Rect (d*C.workspace) (2^(q+2)) := ProverResponseLaw.insert (encoding C fit)

@[simp] theorem gram : (inclusion C fit)ᴴ * inclusion C fit = 1 :=
  OwfCommit.ProverResponseLaw.insert_isometry _

private theorem support {w v : ℕ} (e : Fin w ↪ Fin v) (i : Fin v) (j : Fin w)
    (active : ProverResponseLaw.insert e i j ≠ 0) : i = e j := by
  by_contra absent
  exact active (by simp [ProverResponseLaw.insert, absent])

theorem match_carries : Carries (inclusion C fit) (fun i => (basis (q+2)).symm i (matchBit q)) C.matchFlag := by
  intro i j active
  rw [support (encoding C fit) i j active]
  exact match_label fit C.matchFlag (RewindFlags.zeroSelector C) j

theorem zero_carries : Carries (inclusion C fit) (fun i => (basis (q+2)).symm i (zeroBit q))
    (RewindFlags.zeroSelector C) := by
  intro i j active
  rw [support (encoding C fit) i j active]
  exact zero_label fit C.matchFlag (RewindFlags.zeroSelector C) j

theorem flags : RewindFlags.Flags C (inclusion C fit) (mark (matchBit q)) (mark (zeroBit q)) where
  match_exact := by
    rw [RewindFlags.match_projector]
    exact mark_intertwines (matchBit q) (inclusion C fit) C.matchFlag (match_carries C fit)
  zero_exact := by
    rw [RewindFlags.zero_projector]
    exact mark_intertwines (zeroBit q) (inclusion C fit) (RewindFlags.zeroSelector C) (zero_carries C fit)

/-- Two additional qubits suffice for every logical dimension, including
nonpowers of two and the empty register. -/
def minimumInclusion : Rect (d*C.workspace) (2^(Nat.clog 2 (d*C.workspace)+2)) :=
  inclusion C (Nat.le_pow_clog Nat.one_lt_two _)

def blankInclusion : Rect (d*C.workspace) (2^(q+2)) :=
  ProverResponseLaw.insert (tagged fit (fun _ => false) (fun _ => false))

theorem blankInclusion_canonical :
    blankInclusion C fit = QubitSubspace.inclusion (expandedFit fit) := by
  rw [blankInclusion, tagged_blank, QubitSubspace.inclusion]

/-- A physical preparation word computes the two data-dependent flags from
the unchanged address and blank flags. Its cost is separate from the phase gates. -/
structure Preparation where
  word : WireWord (q+2)
  denotes : run word * blankInclusion C fit = inclusion C fit

namespace Preparation

variable {C fit} (P : Preparation C fit)

theorem prepared_canonical :
    run P.word * QubitSubspace.inclusion (expandedFit fit) = inclusion C fit := by
  rw [← blankInclusion_canonical C fit, P.denotes]

theorem unprepare : run (backward P.word) * inclusion C fit = blankInclusion C fit := by
  rw [← P.denotes, run_backward, ← Matrix.mul_assoc]
  let U : unitaryGroup (Fin (2^(q+2))) ℂ :=
    ⟨run P.word, Matrix.mem_unitaryGroup_iff.mpr (run_unitary P.word)⟩
  rw [show (run P.word)ᴴ * run P.word = 1 from Unitary.coe_star_mul_self U, Matrix.one_mul]

def around (body : WireWord (q+2)) : WireWord (q+2) := P.word ++ body ++ backward P.word

theorem around_length (body : WireWord (q+2)) :
    (P.around body).length = 2 * P.word.length + body.length := by
  simp only [around, List.length_append, backward, List.length_map, List.length_reverse]
  omega

theorem around_denotes (body : WireWord (q+2)) :
    run (P.around body) * blankInclusion C fit = run (backward P.word) * (run body * inclusion C fit) := by
  rw [around, run_append, run_append, Matrix.mul_assoc, Matrix.mul_assoc, P.denotes]

end Preparation

end
end OwfCommit.FlagRegister
