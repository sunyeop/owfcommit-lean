import OwfCommit.Quantum.TranscriptDistance
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Classical interaction with a quantum receiver

Each instrument acts on private receiver memory tensored with the identity on an
untouched reference. Branches carry unnormalized states throughout. Aborting
ends the execution and is recorded along with the last sender message.
-/

namespace OwfCommit.ClassicalInteraction

open Matrix
open scoped BigOperators ComplexOrder ENNReal Kronecker

abbrev JointOperator (privateDim referenceDim : ℕ) :=
  Matrix (Fin privateDim × Fin referenceDim) (Fin privateDim × Fin referenceDim) ℂ

/-- A finite-outcome quantum instrument, with a separate Kraus family for each
classical outcome. A family may be empty. -/
structure Instrument (Outcome : Type) [Fintype Outcome] (dim : ℕ) where
  rank : Outcome → ℕ
  kraus : (outcome : Outcome) → Fin (rank outcome) → Operator dim
  complete : ∑ outcome, ∑ j, (kraus outcome j)ᴴ * kraus outcome j = 1

noncomputable def extendReference (dim referenceDim : ℕ) :
    Operator dim →ₗ[ℂ] JointOperator dim referenceDim :=
  Matrix.kroneckerBilinear.flip (1 : Operator referenceDim)

namespace Instrument

variable {Outcome : Type} [Fintype Outcome] {dim : ℕ}

/-- Select the branch labeled by the measured outcome without dividing by its probability. -/
noncomputable def branch (I : Instrument Outcome dim) {referenceDim : ℕ}
    (outcome : Outcome) (ρ : JointOperator dim referenceDim) :
    JointOperator dim referenceDim :=
  ∑ j, let K := extendReference dim referenceDim (I.kraus outcome j)
       K * ρ * Kᴴ

theorem branch_pos (I : Instrument Outcome dim) {referenceDim : ℕ}
    (outcome : Outcome) {ρ : JointOperator dim referenceDim} (hρ : ρ.PosSemidef) :
    (I.branch outcome ρ).PosSemidef :=
  Matrix.posSemidef_sum _ fun j _ =>
    hρ.mul_mul_conjTranspose_same (extendReference dim referenceDim (I.kraus outcome j))

private theorem extend_complete (I : Instrument Outcome dim) (referenceDim : ℕ) :
    (∑ outcome, ∑ j, (extendReference dim referenceDim (I.kraus outcome j))ᴴ *
      extendReference dim referenceDim (I.kraus outcome j)) = 1 := by
  have h (K : Operator dim) :
      (extendReference dim referenceDim K)ᴴ * extendReference dim referenceDim K =
      extendReference dim referenceDim (Kᴴ * K) := by
    change (K ⊗ₖ (1 : Operator referenceDim))ᴴ * (K ⊗ₖ (1 : Operator referenceDim)) =
      (Kᴴ * K) ⊗ₖ (1 : Operator referenceDim)
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul]
  simp_rw [h, ← map_sum]
  rw [I.complete]
  exact Matrix.one_kronecker_one

theorem sum_branch_trace (I : Instrument Outcome dim) {referenceDim : ℕ}
    (ρ : JointOperator dim referenceDim) : (∑ outcome, (I.branch outcome ρ).trace) = ρ.trace := by
  simp only [branch, Matrix.trace_sum]
  calc
    _ = ∑ outcome, ∑ j,
        ((extendReference dim referenceDim (I.kraus outcome j))ᴴ *
          extendReference dim referenceDim (I.kraus outcome j) * ρ).trace := by
      apply Finset.sum_congr rfl
      intro outcome _
      apply Finset.sum_congr rfl
      intro j _
      exact Matrix.trace_mul_cycle _ _ _
    _ = ρ.trace := by
      simp_rw [← Matrix.trace_sum, ← Finset.sum_mul]
      rw [I.extend_complete, Matrix.one_mul]

end Instrument

/-- The receiver alphabet can be any finite set of classical messages. Each
history and incoming sender message selects a private-memory instrument.
`none` is the public abort outcome. -/
structure QuantumReceiver where
  privateDim : ℕ
  referenceDim : ℕ
  messages : Finset Message
  initial : JointOperator privateDim referenceDim
  initial_pos : initial.PosSemidef
  initial_trace : initial.trace = 1
  step : Transcript → Message → Instrument (Option (↥messages)) privateDim

abbrev QuantumReceiver.Reply (R : QuantumReceiver) := ↥R.messages

/-- A path records only the receiver outcomes and stops on the first abort. -/
def ReplyPath (Reply : Type) : ℕ → Type
  | 0 => Unit
  | k + 1 => Option (Reply × ReplyPath Reply k)

instance replyPathFintype (Reply : Type) [Fintype Reply] :
    (k : ℕ) → Fintype (ReplyPath Reply k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k + 1 => by
      letI := replyPathFintype Reply k
      exact inferInstanceAs (Fintype (Option (Reply × ReplyPath Reply k)))

/-- A public path contains both the sender messages and the receiver outcomes.
The first sender message is retained even when the receiver immediately aborts. -/
def PublicTrace (Reply : Type) : ℕ → Type
  | 0 => Unit
  | k + 1 => Message × Option (Reply × PublicTrace Reply k)

def PublicTrace.path {Reply : Type} : {k : ℕ} → PublicTrace Reply k → ReplyPath Reply k
  | 0, _ => ()
  | _ + 1, (_, none) => none
  | _ + 1, (_, some (r, rest)) => some (r, rest.path)

/-- Replay the actual classical sender on a fixed bit and tape against a fixed
sequence of receiver outcomes. -/
def replay (P : BitProtocol) (R : QuantumReceiver) (n : ℕ)
    (b : Bool) (s : Bits (P.senderCoins n)) :
    (k : ℕ) → Transcript → ReplyPath R.Reply k → PublicTrace R.Reply k
  | 0, _, _ => ()
  | _ + 1, t, none => (P.send n b s t, none)
  | k + 1, t, some (r, rest) =>
    let m := P.send n b s t
    (m, some (r, replay P R n b s k (t ++ [(m, r.val)]) rest))

@[simp] theorem path_replay (P : BitProtocol) (R : QuantumReceiver) (n : ℕ)
    (b : Bool) (s : Bits (P.senderCoins n)) (k : ℕ) (t : Transcript)
    (path : ReplyPath R.Reply k) : (replay P R n b s k t path).path = path := by
  induction k generalizing t with
  | zero => cases path; rfl
  | succ k ih =>
    change Option (R.Reply × ReplyPath R.Reply k) at path
    rcases path with _ | ⟨r, path⟩
    · rfl
    · simp [replay, PublicTrace.path, ih]; rfl

/-- The tape agrees with every sender message on the given transcript. The
predicate checks the same `BitProtocol.send` as honest execution. -/
def followsMessages (P : BitProtocol) (messages : Finset Message) (n : ℕ)
    (b : Bool) (s : Bits (P.senderCoins n)) :
    (k : ℕ) → Transcript → PublicTrace (↥messages) k → Prop
  | 0, _, _ => True
  | _ + 1, t, (m, none) => P.send n b s t = m
  | k + 1, t, (m, some (r, rest)) =>
    P.send n b s t = m ∧ followsMessages P messages n b s k (t ++ [(m, r.val)]) rest

abbrev followsSender (P : BitProtocol) (R : QuantumReceiver) (n : ℕ)
    (b : Bool) (s : Bits (P.senderCoins n)) :=
  followsMessages P R.messages n b s

theorem followsSender_iff_replay (P : BitProtocol) (R : QuantumReceiver) (n : ℕ)
    (b : Bool) (s : Bits (P.senderCoins n)) (k : ℕ) (t : Transcript)
    (u : PublicTrace R.Reply k) :
    followsSender P R n b s k t u ↔ replay P R n b s k t u.path = u := by
  induction k generalizing t with
  | zero => cases u; exact ⟨fun _ => rfl, fun _ => trivial⟩
  | succ k ih =>
    change Message × Option (R.Reply × PublicTrace R.Reply k) at u
    rcases u with ⟨m, _ | ⟨r, rest⟩⟩
    · change P.send n b s t = m ↔
        ((P.send n b s t, none) : Message × Option (R.Reply × PublicTrace R.Reply k)) =
          (m, none)
      simp
    · constructor
      · rintro ⟨hm, ht⟩
        have hr := (ih (t ++ [(m, r.val)]) rest).mp ht
        simp [replay, PublicTrace.path, hm, hr]; rfl
      · intro h
        change ((P.send n b s t, some (r, replay P R n b s k
          (t ++ [(P.send n b s t, r.val)]) rest.path)) :
          Message × Option (R.Reply × PublicTrace R.Reply k)) = (m, some (r, rest)) at h
        have hm : P.send n b s t = m := congrArg Prod.fst h
        refine ⟨hm, (ih (t ++ [(m, r.val)]) rest).mpr ?_⟩
        rw [hm] at h
        exact (Prod.mk.inj (Option.some.inj (Prod.mk.inj h).2)).2

/-- Compose precisely those outcome branches named by the public transcript.
The initial state can be entangled with the reference. -/
noncomputable def QuantumReceiver.runBranch (R : QuantumReceiver) :
    (k : ℕ) → Transcript → PublicTrace R.Reply k →
    JointOperator R.privateDim R.referenceDim → JointOperator R.privateDim R.referenceDim
  | 0, _, _, ρ => ρ
  | _ + 1, t, (m, none), ρ => (R.step t m).branch none ρ
  | k + 1, t, (m, some (r, rest)), ρ =>
    R.runBranch k (t ++ [(m, r.val)]) rest ((R.step t m).branch (some r) ρ)

theorem QuantumReceiver.runBranch_pos (R : QuantumReceiver) (k : ℕ)
    (t : Transcript) (u : PublicTrace R.Reply k)
    {ρ : JointOperator R.privateDim R.referenceDim} (hρ : ρ.PosSemidef) :
    (R.runBranch k t u ρ).PosSemidef := by
  induction k generalizing t ρ with
  | zero => exact hρ
  | succ k ih =>
    change Message × Option (R.Reply × PublicTrace R.Reply k) at u
    rcases u with ⟨m, _ | ⟨r, rest⟩⟩
    · exact (R.step t m).branch_pos none hρ
    · exact ih _ _ ((R.step t m).branch_pos (some r) hρ)

/-- Summing the terminal branch probabilities over receiver outcomes conserves
the input trace for each sender tape. -/
theorem sum_replay_trace (P : BitProtocol) (R : QuantumReceiver) (n : ℕ)
    (b : Bool) (s : Bits (P.senderCoins n)) (k : ℕ) (t : Transcript)
    (ρ : JointOperator R.privateDim R.referenceDim) :
    (∑ path, (R.runBranch k t (replay P R n b s k t path) ρ).trace) = ρ.trace := by
  induction k generalizing t ρ with
  | zero =>
    change (∑ _ : Unit, ρ.trace) = ρ.trace
    simp
  | succ k ih =>
    let m := P.send n b s t
    change (∑ path : Option (R.Reply × ReplyPath R.Reply k),
      (R.runBranch (k + 1) t (replay P R n b s (k + 1) t path) ρ).trace) = ρ.trace
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    simp only [replay, QuantumReceiver.runBranch]
    change ((R.step t m).branch none ρ).trace +
      ∑ r : R.Reply, ∑ path : ReplyPath R.Reply k,
        (R.runBranch k (t ++ [(m, r.val)])
          (replay P R n b s k (t ++ [(m, r.val)]) path)
          ((R.step t m).branch (some r) ρ)).trace = ρ.trace
    simp_rw [ih]
    have hs := (R.step t m).sum_branch_trace ρ
    rw [Fintype.sum_option] at hs
    exact hs

/-- The finite union of the terminal transcript sets of both bits and all
sender tapes. Zero-probability paths can be included. -/
noncomputable def terminalLabels (P : BitProtocol) (n : ℕ) (R : QuantumReceiver) :
    Finset (PublicTrace R.Reply (P.rounds n)) := by
  classical
  exact Finset.univ.image fun x : Bool × Bits (P.senderCoins n) × ReplyPath R.Reply (P.rounds n) =>
    replay P R n x.1 x.2.1 (P.rounds n) [] x.2.2

abbrev Label (P : BitProtocol) (n : ℕ) (R : QuantumReceiver) := ↥(terminalLabels P n R)

noncomputable def replayLabel (P : BitProtocol) (R : QuantumReceiver) (n : ℕ)
    (b : Bool) (s : Bits (P.senderCoins n)) (path : ReplyPath R.Reply (P.rounds n)) :
    Label P n R := by
  classical
  refine ⟨replay P R n b s (P.rounds n) [] path, ?_⟩
  exact Finset.mem_image.mpr ⟨(b, s, path), Finset.mem_univ _, rfl⟩

theorem replayLabel_injective (P : BitProtocol) (R : QuantumReceiver) (n : ℕ)
    (b : Bool) (s : Bits (P.senderCoins n)) : Function.Injective (replayLabel P R n b s) := by
  intro p q h
  have hp := congrArg (fun x : Label P n R => x.val.path) h
  simpa [replayLabel] using hp

/-- Sum the quantum states of all measured execution paths with this label,
holding the sender tape fixed. -/
noncomputable def tapeBlock (P : BitProtocol) (R : QuantumReceiver) (n : ℕ)
    (b : Bool) (s : Bits (P.senderCoins n)) (u : Label P n R) :
    JointOperator R.privateDim R.referenceDim := by
  classical
  exact ∑ path, if replayLabel P R n b s path = u then
    R.runBranch (P.rounds n) [] u.val R.initial else 0

theorem tapeBlock_eq (P : BitProtocol) (R : QuantumReceiver) (n : ℕ)
    (b : Bool) (s : Bits (P.senderCoins n)) (u : Label P n R) :
    tapeBlock P R n b s u = by
      classical
      exact if followsSender P R n b s (P.rounds n) [] u.val then
        R.runBranch (P.rounds n) [] u.val R.initial else 0 := by
  classical
  by_cases h : followsSender P R n b s (P.rounds n) [] u.val
  · have hr : replayLabel P R n b s u.val.path = u :=
      Subtype.ext ((followsSender_iff_replay P R n b s (P.rounds n) [] u.val).mp h)
    simp only [tapeBlock, ite_eq_left h]
    rw [Finset.sum_eq_single u.val.path]
    · rw [ite_eq_left hr]
    · intro path _ hn
      exact ite_eq_right fun he => hn (replayLabel_injective P R n b s (he.trans hr.symm))
    · simp
  · simp only [tapeBlock, ite_eq_right h]
    apply Finset.sum_eq_zero
    intro path _
    apply ite_eq_right
    intro he
    have hv := congrArg Subtype.val he
    have hp : path = u.val.path := by simpa [replayLabel] using congrArg PublicTrace.path hv
    apply h
    exact (followsSender_iff_replay P R n b s (P.rounds n) [] u.val).mpr (hp ▸ hv)

theorem sum_tapeBlock_trace (P : BitProtocol) (R : QuantumReceiver) (n : ℕ)
    (b : Bool) (s : Bits (P.senderCoins n)) :
    (∑ u : Label P n R, (tapeBlock P R n b s u).trace) = 1 := by
  classical
  simp only [tapeBlock, Matrix.trace_sum, apply_ite, Matrix.trace_zero]
  rw [Finset.sum_comm]
  calc
    _ = ∑ path, (R.runBranch (P.rounds n) [] (replay P R n b s (P.rounds n) [] path)
        R.initial).trace := by
      apply Finset.sum_congr rfl
      intro path _
      rw [Finset.sum_eq_single (replayLabel P R n b s path)]
      · rw [ite_eq_left rfl]
        rfl
      · intro u _ hu
        exact ite_eq_right (Ne.symm hu)
      · simp
    _ = 1 := (sum_replay_trace P R n b s (P.rounds n) [] R.initial).trans R.initial_trace

/-- Uniform fraction of honest tapes that agree with all sender messages in
this transcript. -/
noncomputable def compatibleWeight (P : BitProtocol) (R : QuantumReceiver) (n : ℕ)
    (b : Bool) (u : Label P n R) : ℝ := by
  classical
  exact (Fintype.card (Bits (P.senderCoins n)) : ℝ)⁻¹ *
    ∑ s : Bits (P.senderCoins n), if followsSender P R n b s (P.rounds n) [] u.val then 1 else 0

/-- Receiver/reference block for the named transcript, averaged over the
independent uniformly random sender tape. -/
noncomputable def block (P : BitProtocol) (R : QuantumReceiver) (n : ℕ)
    (b : Bool) (u : Label P n R) : JointOperator R.privateDim R.referenceDim :=
  (Fintype.card (Bits (P.senderCoins n)) : ℝ)⁻¹ •
    ∑ s : Bits (P.senderCoins n), tapeBlock P R n b s u

theorem block_eq_weight_smul (P : BitProtocol) (R : QuantumReceiver) (n : ℕ)
    (b : Bool) (u : Label P n R) :
    block P R n b u = compatibleWeight P R n b u • R.runBranch (P.rounds n) [] u.val R.initial := by
  classical
  rw [block, compatibleWeight, mul_smul, Finset.sum_smul]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  rw [tapeBlock_eq]
  by_cases h : followsSender P R n b s (P.rounds n) [] u.val <;> simp [h]

theorem compatibleWeight_nonneg (P : BitProtocol) (R : QuantumReceiver) (n : ℕ)
    (b : Bool) (u : Label P n R) : 0 ≤ compatibleWeight P R n b u := by
  unfold compatibleWeight
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro s _
  split <;> norm_num

theorem block_pos (P : BitProtocol) (R : QuantumReceiver) (n : ℕ)
    (b : Bool) (u : Label P n R) : (block P R n b u).PosSemidef := by
  rw [block_eq_weight_smul]
  exact (R.runBranch_pos _ _ _ R.initial_pos).smul (compatibleWeight_nonneg P R n b u)

theorem sum_block_trace (P : BitProtocol) (R : QuantumReceiver) (n : ℕ) (b : Bool) :
    (∑ u : Label P n R, (block P R n b u).trace) = 1 := by
  simp only [block, Matrix.trace_smul, Matrix.trace_sum]
  rw [← Finset.smul_sum, Finset.sum_comm]
  simp only [sum_tapeBlock_trace, Finset.sum_const, Finset.card_univ, nsmul_one]
  have h : (Fintype.card (Bits (P.senderCoins n)) : ℝ) ≠ 0 := by positivity
  rw [← Complex.ofReal_natCast, Complex.real_smul, ← Complex.ofReal_mul,
    inv_mul_cancel₀ h, Complex.ofReal_one]

/-- Marginal probability of the public transcript and abort flag. -/
noncomputable def probability (P : BitProtocol) (R : QuantumReceiver) (n : ℕ)
    (b : Bool) (u : Label P n R) : ℝ := (block P R n b u).trace.re

theorem probability_nonneg (P : BitProtocol) (R : QuantumReceiver) (n : ℕ)
    (b : Bool) (u : Label P n R) : 0 ≤ probability P R n b u :=
  (Complex.nonneg_iff.mp (block_pos P R n b u).trace_nonneg).1

theorem sum_probability (P : BitProtocol) (R : QuantumReceiver) (n : ℕ) (b : Bool) :
    (∑ u : Label P n R, probability P R n b u) = 1 := by
  exact (map_sum Complex.reAddGroupHom _ _).symm.trans
    (congrArg Complex.re (sum_block_trace P R n b))

theorem probability_eq_weight_trace (P : BitProtocol) (R : QuantumReceiver) (n : ℕ)
    (b : Bool) (u : Label P n R) :
    probability P R n b u = compatibleWeight P R n b u *
      (R.runBranch (P.rounds n) [] u.val R.initial).trace.re := by
  rw [probability, block_eq_weight_smul, Matrix.trace_smul, Complex.real_smul,
    Complex.re_ofReal_mul]

private theorem trace_eq_ofReal {d r : ℕ} {ρ : JointOperator d r} (hρ : ρ.PosSemidef) :
    ρ.trace = (ρ.trace.re : ℂ) := by
  apply Complex.ext
  · simp
  · simpa using (Complex.nonneg_iff.mp hρ.trace_nonneg).2.symm

/-- Common conditional receiver/reference state. The choice on a
zero-probability branch is the initial density operator. -/
noncomputable def conditional (P : BitProtocol) (R : QuantumReceiver) (n : ℕ)
    (u : Label P n R) : JointOperator R.privateDim R.referenceDim :=
  let A := R.runBranch (P.rounds n) [] u.val R.initial
  if A.trace.re = 0 then R.initial else A.trace.re⁻¹ • A

theorem conditional_pos (P : BitProtocol) (R : QuantumReceiver) (n : ℕ)
    (u : Label P n R) : (conditional P R n u).PosSemidef := by
  have hA := R.runBranch_pos (P.rounds n) [] u.val R.initial_pos
  unfold conditional
  dsimp only
  split
  · exact R.initial_pos
  · exact hA.smul (inv_nonneg.mpr (Complex.nonneg_iff.mp hA.trace_nonneg).1)

theorem conditional_trace (P : BitProtocol) (R : QuantumReceiver) (n : ℕ)
    (u : Label P n R) : (conditional P R n u).trace = 1 := by
  let A := R.runBranch (P.rounds n) [] u.val R.initial
  have hA : A.PosSemidef := R.runBranch_pos (P.rounds n) [] u.val R.initial_pos
  change (if A.trace.re = 0 then R.initial else A.trace.re⁻¹ • A).trace = 1
  split
  · exact R.initial_trace
  · rename_i h
    rw [Matrix.trace_smul, Complex.real_smul]
    conv_lhs => arg 2; rw [trace_eq_ofReal hA]
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ h, Complex.ofReal_one]

/-- The conditional quantum state depends only on the public interaction.
The committed bit enters the final state only through transcript probabilities. -/
theorem block_eq_probability_smul (P : BitProtocol) (R : QuantumReceiver) (n : ℕ)
    (b : Bool) (u : Label P n R) :
    block P R n b u = probability P R n b u • conditional P R n u := by
  rw [probability_eq_weight_trace, block_eq_weight_smul]
  let A := R.runBranch (P.rounds n) [] u.val R.initial
  have hA : A.PosSemidef := R.runBranch_pos (P.rounds n) [] u.val R.initial_pos
  change compatibleWeight P R n b u • A =
    (compatibleWeight P R n b u * A.trace.re) •
      (if A.trace.re = 0 then R.initial else A.trace.re⁻¹ • A)
  by_cases h : A.trace.re = 0
  · have hzero : A = 0 := hA.trace_eq_zero_iff.mp (by
      rw [trace_eq_ofReal hA, h, Complex.ofReal_zero])
    rw [h, hzero, mul_zero, smul_zero, zero_smul]
  · rw [ite_eq_right h, ← mul_smul, mul_assoc, mul_inv_cancel₀ h, mul_one]

noncomputable def jointToOperator {d r : ℕ} (ρ : JointOperator d r) : Operator (d * r) :=
  ρ.submatrix finProdFinEquiv.symm finProdFinEquiv.symm

theorem jointToOperator_pos {d r : ℕ} {ρ : JointOperator d r} (hρ : ρ.PosSemidef) :
    (jointToOperator ρ).PosSemidef := hρ.submatrix _

theorem trace_jointToOperator {d r : ℕ} (ρ : JointOperator d r) :
    (jointToOperator ρ).trace = ρ.trace :=
  Equiv.sum_comp finProdFinEquiv.symm fun i => ρ i i

/-- The full final view, including the public transcript, the abort outcome,
the receiver memory, and the untouched reference. -/
noncomputable def views (P : BitProtocol) (n : ℕ) (R : QuantumReceiver) : ReceiverViews := by
  classical
  exact TranscriptDistance.views (probability P R n) (fun u => jointToOperator (conditional P R n u))
    (probability_nonneg P R n) (sum_probability P R n)
    (fun u => jointToOperator_pos (conditional_pos P R n u))
    (fun u => (trace_jointToOperator _).trans (conditional_trace P R n u))

/-- The assembled cq view consists of the blocks output by the operational game. -/
theorem views_state (P : BitProtocol) (n : ℕ) (R : QuantumReceiver) (b : Bool) :
    (views P n R).state b = by
      classical
      exact reindex (Fintype.equivFin _) (Fintype.equivFin _)
        (blockDiagonal fun u : Label P n R => jointToOperator (block P R n b u)) := by
  classical
  have h : TranscriptDistance.weightedBlocks (probability P R n b)
      (fun u => jointToOperator (conditional P R n u)) =
      blockDiagonal (fun u : Label P n R => jointToOperator (block P R n b u)) := by
    unfold TranscriptDistance.weightedBlocks
    congr 1
    funext u
    rw [block_eq_probability_smul]
    ext i j
    exact Complex.real_smul.symm
  change reindex (Fintype.equivFin _) (Fintype.equivFin _)
      (TranscriptDistance.weightedBlocks (probability P R n b)
        (fun u => jointToOperator (conditional P R n u))) = _
  rw [h]

theorem traceDistance_views (P : BitProtocol) (n : ℕ) (R : QuantumReceiver) :
    (views P n R).traceDistance =
      ENNReal.ofReal ((∑ u : Label P n R, |probability P R n false u - probability P R n true u|) / 2) := by
  classical
  unfold views
  exact TranscriptDistance.traceDistance_views _ _ _ _ _ _

end OwfCommit.ClassicalInteraction
