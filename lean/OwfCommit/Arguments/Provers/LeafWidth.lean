import OwfCommit.Arguments.Provers.LeafBlocks
import OwfCommit.Arguments.Provers.ResponseLeaf
import OwfCommit.Arguments.Provers.RowRegister

/-! Count the quantum output coordinates used by the registered opening.
The hidden measurement paths are Kraus indices of the local preparation. -/
namespace OwfCommit.NPLeafWidth

open ClassicalInteraction ArgumentReduction RelationExecution ProverInstruments
open HamiltonianProtocol ProverResponseLaw RecordedConflict
open NPLocalResponse NPReachableRows NPRowRegister
open scoped Classical
noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.NPResponseLeaf.branches OwfCommit.NPResponseLeaf.coherentTest
  OwfCommit.NPResponseLeaf.programAt OwfCommit.NPResponseLeaf.edgeAt
  OwfCommit.NPResponseLeaf.liveRow from OwfCommit.Arguments.Provers.ResponseLeaf
open private OwfCommit.RecordedConflict.ControlProgram.reference from OwfCommit.Recording.RecordedConflict

section Leaf

variable {R : Relation} {U : Family R} {A : U.Program} {P : BitProtocol} {n m : ℕ}
  (p : Prepared (U.machines.Memory A n) P n) (s : Fin m)

/-- Each leaf has one coherent workspace and, for a real edge, a copy
of that workspace for each of the two controlled recorded branches. -/
theorem labels_dim :
    (NPResponseLeaf.labels p s).dim = workDim p +
      ((edgeOrder p.graph.vertices)[s.val]?).elim 0 (fun _ => 2 * workDim p) := by
  let branches := OwfCommit.NPResponseLeaf.branches p s
  change Fintype.card (Σ b : Bool, Fin (branches b).dim) = _
  rw [Fintype.card_sigma,Fintype.sum_bool,Fintype.card_fin,Fintype.card_fin]
  let edge := (edgeOrder p.graph.vertices)[s.val]?
  let G := OwfCommit.NPResponseLeaf.programAt p edge
  change Fintype.card (Fin G.dim ⊕ Fin G.dim) + workDim p = workDim p + edge.elim _ _
  rw [Fintype.card_sum,Fintype.card_fin]
  unfold G
  cases edge with
  | none =>
    change 0 + 0 + workDim p = workDim p + 0
    simp
  | some e =>
    change workDim p + workDim p + workDim p = workDim p + 2 * workDim p
    rw [two_mul,Nat.add_assoc]

theorem labels_dim_le : (NPResponseLeaf.labels p s).dim ≤ 3 * workDim p := by
  rw [labels_dim]
  cases (edgeOrder p.graph.vertices)[s.val]? <;> simp only [Option.elim_none,Option.elim_some] <;> omega

end Leaf

section Registered

variable {R : Relation} (U : Family R) (A : U.Program) (P : BitProtocol) (n : ℕ)
  (T : Register (U.Control A n))

def rowWorkspace (r : T.Key) : ℕ :=
  let row := r.val
  workDim (OwfCommit.NPResponseLeaf.liveRow U A P n row.statement row.graph row.repetition row.commitments
    (T.dim_pos row r.property) row.control)

def registeredLeaf {m : ℕ} (q : Fin m × T.Key) : OpeningTest :=
  let r := q.2.val
  NPResponseLeaf.liveLabels U A P n r.statement r.graph r.repetition r.commitments
    (T.dim_pos r q.2.property) r.control q.1

theorem liveLabels_dim_le {m : ℕ} (q : Fin m × T.Key) :
    (registeredLeaf U A P n T q).dim ≤ 3 * rowWorkspace U A P n T q.2 :=
  labels_dim_le _ _

end Registered

section Shared

variable {C : Type} (encode : Row C ↪ Message) (width slots slotBits responseQubits : ℕ)

local notation "L" => Fin slots × (bounded encode width).Key

/-- Count the actual shared output basis, before padding to qubits. -/
theorem shared_dim_eq {X : Type} [Fintype X] (leaf : X → OpeningTest) :
    (NPLeafBlocks.test leaf).dim = Fintype.card (Σ i, Fin (leaf i).dim) := rfl

theorem bounded_shared_dim_le (leaf : L → OpeningTest)
    (slotBound : slots ≤ 2^slotBits) (leafBound : ∀ i, (leaf i).dim ≤ 3 * 2^responseQubits) :
    (NPLeafBlocks.test leaf).dim ≤ 2^(slotBits + width + responseQubits + 3) := by
  rw [shared_dim_eq,Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have localBound (i : L) : (leaf i).dim ≤ 2^(responseQubits+2) :=
    (leafBound i).trans (by
      rw [pow_add,Nat.mul_comm (2^responseQubits) (2^2)]
      exact Nat.mul_le_mul_right _ (by decide : 3 ≤ 2^2))
  calc
    _ ≤ ∑ _ : L, 2^(responseQubits+2) := Finset.sum_le_sum (fun i _ => localBound i)
    _ = (slots * Fintype.card (bounded encode width).Key) * 2^(responseQubits+2) := by
      simp [Finset.sum_const,Fintype.card_prod]
    _ ≤ (2^slotBits * 2^(width+1)) * 2^(responseQubits+2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul slotBound (bounded_card_lt encode width).le)
    _ = _ := by rw [← pow_add,← pow_add]; congr 1; omega

/-- Include the rejection block of the installed opening channel. -/
theorem bounded_installed_qubits (leaf : L → OpeningTest) (memory memoryQubits : ℕ)
    (slotBound : slots ≤ 2^slotBits) (leafBound : ∀ i, (leaf i).dim ≤ 3 * 2^responseQubits)
    (memoryBound : memory ≤ 2^memoryQubits) :
    Nat.clog 2 ((NPLeafBlocks.test leaf).dim + memory) ≤
      max (slotBits + width + responseQubits + 3) memoryQubits + 1 := by
  let k := slotBits + width + responseQubits + 3
  let q := max k memoryQubits
  have output : (NPLeafBlocks.test leaf).dim ≤ 2^q :=
    (bounded_shared_dim_le encode width slots slotBits responseQubits leaf slotBound leafBound).trans
      (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have reserve : memory ≤ 2^q := memoryBound.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  change (NPLeafBlocks.test leaf).dim + memory ≤ 2^(q+1)
  rw [pow_succ,Nat.mul_two]
  exact Nat.add_le_add output reserve

end Shared

section Output

variable {R : Relation} (U : Family R) (A : U.Program) (P : BitProtocol) (n : ℕ)
  (encode : Row (U.Control A n) ↪ Message) (width slots slotBits responseQubits memory memoryQubits : ℕ)

local notation "T" => bounded encode width

/-- The registered live labels give the stated output-qubit bound on a
single common register. The bound uses the local response workspace. -/
theorem registered_output_qubits (slotBound : slots ≤ 2^slotBits)
    (workspaceBound : ∀ r : (T).Key, rowWorkspace U A P n T r ≤ 2^responseQubits)
    (memoryBound : memory ≤ 2^memoryQubits) :
    Nat.clog 2 ((NPLeafBlocks.test (registeredLeaf (m := slots) U A P n T)).dim + memory) ≤
      max (slotBits + width + responseQubits + 3) memoryQubits + 1 := by
  apply bounded_installed_qubits encode width slots slotBits responseQubits _ memory memoryQubits slotBound _ memoryBound
  intro i
  exact (liveLabels_dim_le U A P n T i).trans (Nat.mul_le_mul_left _ (workspaceBound i.2))

end Output
end
end OwfCommit.NPLeafWidth
