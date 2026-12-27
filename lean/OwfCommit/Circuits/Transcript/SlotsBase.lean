import OwfCommit.Circuits.Transcript.Bank
import OwfCommit.Circuits.Simulation.OracleBase

/-!
# Physical bit layout of the transcript log

Each round is assigned one consecutive block of B+2 qubits. Unused
blocks are zero. A fixed XOR translates the physical all-zero word to
the empty transcript register, including its delimiter.
-/
namespace OwfCommit.TranscriptCircuit

open SequentialSoundness (logSquaredRounds logSquaredRounds_le)
open FiniteGateSet (basis)
open TranscriptBridge.Terminal (Writer)
open TranscriptBuffer (Register bits start)
open CircuitClassical (mix)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open private OwfCommit.CircuitClassical.of_mix from OwfCommit.Circuits.GateLists.ClassicalTranslation

/-- The physical code word for a logical transcript register. -/
def slotCode {B : ℕ} (v : Register B) : Bits (B+2) :=
  mix ((basis _).symm v) ((basis _).symm (start B))

theorem slotCode_start (B : ℕ) : slotCode (start B) = fun _ => false := by
  funext k
  simp [slotCode,mix]

theorem slotCode_bits {B : ℕ} (v : Register B) :
    List.ofFn (slotCode v) = List.zipWith (· ^^ ·) (bits v) (bits (start B)) :=
  OwfCommit.CircuitClassical.of_mix _ _

private def oneSlot {g w : ℕ} (i : Fin g) (v : Bits w) : Bits (g*w) :=
  fun k => if h : i.val*w ≤ k.val ∧ k.val < i.val*w+w then
    v ⟨k.val-i.val*w,by omega⟩ else false

private theorem oneSlot_list {g w : ℕ} (i : Fin g) (v : Bits w) :
    List.ofFn (oneSlot i v) = List.replicate (i.val*w) false ++
      List.ofFn v ++ List.replicate ((g-(i.val+1))*w) false := by
  apply List.ext_getElem
  · simp only [List.length_ofFn,List.length_append,List.length_replicate]
    rw [← Nat.succ_mul,← Nat.add_mul,Nat.add_sub_of_le i.isLt]
  intro k hk ht
  rw [List.getElem_ofFn]
  by_cases lo : k < i.val*w
  · rw [List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simpa using lo),List.getElem_replicate]
    unfold oneSlot
    rw [dite_eq_right (fun h => lo.not_ge h.1)]
  by_cases mid : k < i.val*w+w
  · rw [List.getElem_append_left (by simpa using mid),
      List.getElem_append_right (by simpa using Nat.le_of_not_gt lo),List.getElem_ofFn]
    unfold oneSlot
    rw [dite_eq_left ⟨Nat.le_of_not_gt lo,mid⟩]
    exact congrArg v (Fin.ext (by simp))
  rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt mid),List.getElem_replicate]
  unfold oneSlot
  rw [dite_eq_right (fun h => mid h.2)]

private theorem oneSlot_at {g w : ℕ} (i : Fin g) (v : Bits w) (r : Fin g) (j : Fin w) :
    oneSlot i v (finProdFinEquiv (r,j)) = if r = i then v j else false := by
  have idx : (finProdFinEquiv (r,j)).val = r.val*w+j.val := by
    change j.val + w*r.val = _
    rw [Nat.add_comm,Nat.mul_comm]
  unfold oneSlot
  by_cases eq : r = i
  · subst r
    rw [ite_eq_left rfl,dite_eq_left (by rw [idx]; omega)]
    exact congrArg v (Fin.ext (by simp only [idx]; omega))
  rw [ite_eq_right eq,dite_eq_right]
  rw [idx]
  rcases lt_or_gt_of_ne (show r.val ≠ i.val from fun e => eq (Fin.ext e)) with lt | gt
  · have h := Nat.mul_le_mul_right w (show r.val+1 ≤ i.val from lt)
    rw [Nat.succ_mul] at h
    omega
  · have h := Nat.mul_le_mul_right w (show i.val+1 ≤ r.val from gt)
    rw [Nat.succ_mul] at h
    omega

def slotIndex {n : ℕ} (i : Fin (logSquaredRounds n)) : Fin ((n+1)^2) :=
  Fin.castLE (logSquaredRounds_le n) i

/-- The mask on all physical wires. Its only potentially nonzero block
is the register assigned to the current round. -/
def mask (W : Writer) (B n : ℕ) (i : Fin (logSquaredRounds n)) (z : Message) :
    Bits ((n+1)^2*(B+2)) :=
  oneSlot (slotIndex i) (slotCode (W.step B B z (start B)))

theorem mask_list (W : Writer) (B n : ℕ) (i : Fin (logSquaredRounds n)) (z : Message) :
    List.ofFn (mask W B n i z) = List.replicate (i.val*(B+2)) false ++
      List.zipWith (· ^^ ·) (bits (W.step B B z (start B))) (bits (start B)) ++
      List.replicate (((n+1)^2-(i.val+1))*(B+2)) false := by
  rw [mask,oneSlot_list,slotCode_bits]
  rfl

theorem mask_at (W : Writer) (B n : ℕ) (i : Fin (logSquaredRounds n)) (z : Message)
    (r : Fin ((n+1)^2)) (j : Fin (B+2)) :
    mask W B n i z (finProdFinEquiv (r,j)) =
      if r = slotIndex i then slotCode (W.step B B z (start B)) j else false :=
  oneSlot_at _ _ _ _

end
end OwfCommit.TranscriptCircuit
