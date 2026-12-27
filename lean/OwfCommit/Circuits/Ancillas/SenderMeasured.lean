import OwfCommit.Circuits.Ancillas.SenderPorts

/-!
# Direct measured semantics of a fresh sender call

Initialize temporary qubits in the computational zero state. Execute
the original adaptive instructions, including measurements at the time
specified by the sender. Read the temporary register only after this
execution. Grouping the outcomes gives the sender channels on the
retained data and an arbitrary reference.
-/
namespace OwfCommit.CircuitFreshSender
open Matrix ClassicalInteraction
open CircuitDefer (Program Valid path record cost evolve)
open FreshAncilla (results bits slice port action)
open CHVStartupWirePadding (pairBasis)
open RewindCircuit (Rect extend extend_mul extend_adjoint)
open CircuitContinuation (Report)
open scoped Classical
open private OwfCommit.InstrumentDilation.extend_sandwich from OwfCommit.Quantum.InstrumentDilation
open private OwfCommit.NativeResponseSectors.insert_gram from OwfCommit.Extraction.NativeResponseSectors

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 680000
set_option maxRecDepth 2900

variable {q w s r : ℕ} (A : Program (q+w) s) (ok : Valid A)

def embedWork (q : ℕ) (u : Fin (2^w)) : Rect (2^q) (2^(q+w)) :=
  ProverResponseLaw.insert ⟨fun i => pairBasis q w (i,u),
    fun _ _ e => congrArg Prod.fst ((pairBasis q w).injective e)⟩

theorem embedWork_gram (q : ℕ) (u : Fin (2^w)) :
    (embedWork q u)ᴴ * embedWork q u = 1 :=
  OwfCommit.NativeResponseSectors.insert_gram _

def workInput (q w r : ℕ) (ρ : Operator (2^q*r)) : Operator (2^(q+w)*r) :=
  let Z := extend r (embedWork q (0 : Fin (2^w)))
  Z * ρ * Zᴴ

def workBlock (q : ℕ) (u v : Fin (2^w)) (r : ℕ) (σ : Operator (2^(q+w)*r)) :
    Operator (2^q*r) :=
  (extend r (embedWork q u))ᴴ * σ * extend r (embedWork q v)

def measured (r : ℕ) (ρ : Operator (2^q*r)) (h : Bits s) (u : Fin (2^w)) :=
  workBlock q u u r (CircuitDefer.measured A r (workInput q w r ρ) h)

theorem slice_factor (u : Fin (2^w)) (h : Bits s) :
    slice A u h = (embedWork q u)ᴴ * path A h * embedWork q (0 : Fin (2^w)) := by
  ext i j : 1
  simp [slice,embedWork,Matrix.mul_apply,ProverResponseLaw.insert,ite_mul,mul_ite]

theorem measured_slice (r : ℕ) (ρ : Operator (2^q*r)) (h : Bits s) (u : Fin (2^w)) :
    measured A r ρ h u = evolve r (slice A u h) ρ := by
  rw [measured,CircuitDefer.measured_path,slice_factor]
  simp only [workBlock,workInput,evolve,extend_mul,extend_adjoint,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

/-- The action used for sending a message has the same measured
operator for each pair of work value and adaptive history. -/
theorem action_measured (report : Bits (w+s) → Report) (h : Bits s) (u : Fin (2^w))
    (ρ : JointOperator (2^q) r) :
    jointToOperator ((action A ok report).instrument.branch ((results w s).symm (u,h)) ρ) =
      measured A r (jointToOperator ρ) h u := by
  rw [FreshAncilla.branch_result,measured_slice,evolve,
    OwfCommit.InstrumentDilation.extend_sandwich]
  rfl

include ok in
/-- The deferred gate word has the expected cross blocks even before
measuring the work register or the classical record. -/
theorem deferred_block (fuel : ℕ) (enough : 66 * cost A ≤ fuel) (r : ℕ)
    (ρ : Operator (2^q*r)) (h k : Bits s) (u v : Fin (2^w)) :
    workBlock q u v r (CircuitDefer.block (q+w) h k r
      (CircuitDefer.deferred A fuel r (workInput q w r ρ))) =
      extend r (slice A u h) * ρ * (extend r (slice A v k))ᴴ := by
  rw [CircuitDefer.deferred_block A ok fuel enough,slice_factor,slice_factor]
  simp only [workBlock,workInput,extend_mul,extend_adjoint,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

include ok in
theorem deferral (fuel : ℕ) (enough : 66 * cost A ≤ fuel) (r : ℕ)
    (ρ : Operator (2^q*r)) (h : Bits s) (u : Fin (2^w)) :
    workBlock q u u r (CircuitDefer.block (q+w) h h r
      (CircuitDefer.deferred A fuel r (workInput q w r ρ))) =
      measured A r ρ h u := by
  rw [CircuitDefer.deferral A ok fuel enough]
  rfl

theorem discard_measured (r : ℕ) (ρ : Operator (2^q*r)) :
    (CompiledViews.withReference (discard A ok) r).apply ρ =
      ∑ h : Bits s, ∑ u : Fin (2^w), measured A r ρ h u := by
  simp only [measured_slice]
  let f := fun p : Fin (2^w) × Bits s => evolve r (slice A p.1 p.2) ρ
  exact ((results w s).sum_comp f).trans (Fintype.sum_prod_type_right f)

include ok in
theorem port_discard_measured (r : ℕ) (ρ : Operator (2^q*r)) :
    (CompiledViews.withReference (port A).discard r).apply ρ =
      ∑ h : Bits s, ∑ u : Fin (2^w), measured A r ρ h u :=
  (discard_joint A ok r ρ).trans (discard_measured A ok r ρ)

variable (t : Bits (w+s) → Bool) (b : Bool)

theorem binary_measured (ρ : JointOperator (2^q) r) :
    jointToOperator ((binary A ok t).branch b ρ) =
      ∑ h : Bits s, ∑ u : Fin (2^w),
        if t (bits u h) = b then measured A r (jointToOperator ρ) h u else 0 := by
  let f := fun p : Fin (2^w) × Bits s => if t (bits p.1 p.2) = b then
    measured A r (jointToOperator ρ) p.2 p.1 else 0
  refine Eq.trans ?_ (((results w s).sum_comp f).trans (Fintype.sum_prod_type_right f))
  ext i j : 1
  simp only [Instrument.branch,binary,jointToOperator,Matrix.submatrix_apply,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  by_cases yes : t (bits (results w s k).1 (results w s k).2) = b
  · rw [ite_eq_left yes]
    unfold f
    rw [ite_eq_left yes,measured_slice,evolve,OwfCommit.InstrumentDilation.extend_sandwich]
    rfl
  · simp [yes,f]

include ok in
theorem port_binary_measured (L : Fin (2^(w+s+2)) → Bool)
    (e : ∀ h, L (record h) = t h) (ρ : JointOperator (2^q) r) :
    jointToOperator (((port A).test L).branch b ρ) =
      ∑ h : Bits s, ∑ u : Fin (2^w),
        if t (bits u h) = b then measured A r (jointToOperator ρ) h u else 0 := by
  rw [binary_joint A ok t b L e,binary_measured]

end
end OwfCommit.CircuitFreshSender
