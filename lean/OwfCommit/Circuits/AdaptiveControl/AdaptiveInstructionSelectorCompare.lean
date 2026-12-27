import OwfCommit.Circuits.AdaptiveControl.AdaptiveInstructionLayer
import OwfCommit.Opening.OpeningNativeExchange

/-! Test a saved binary key by toggling the existing enable wire. -/
namespace OwfCommit.AdaptiveInstructionSelectorCompare

open ClassicalInteraction Matrix SimulatorCost FiniteGateSet TwoPhaseCommitment
open OpeningControlledGate (Word)
open OpeningNativeControl (bits dataWire enableWire scratchWire)
open AdaptiveInstructionLayer (savedWire sector)

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

open private OwfCommit.AdaptiveInstructionLayer.coord OwfCommit.AdaptiveInstructionLayer.coord_at
  from OwfCommit.Circuits.AdaptiveControl.AdaptiveInstructionLayer
open private OwfCommit.OpeningNativeControl.data_ne_enable OwfCommit.OpeningNativeControl.data_ne_scratch
  OwfCommit.OpeningNativeControl.enable_ne_scratch from OwfCommit.Opening.OpeningNativeControl
open private OwfCommit.NativeResponseSectors.multiply_insert from OwfCommit.Extraction.NativeResponseSectors

private def controls (q w : ℕ) : List (Fin (q+w+2)) := (List.finRange w).map (savedWire q)

private theorem distinct (q w : ℕ) :
    (enableWire (q+w) :: scratchWire (q+w) :: controls q w).Nodup := by
  have h : (controls q w).Nodup := (List.nodup_finRange w).map (fun i j eq => by
    apply Fin.ext
    have vals := congrArg (fun k : Fin (q+w+2) => k.val) eq
    change q+i.val = q+j.val at vals
    omega)
  refine .cons ?_ (.cons ?_ h)
  · intro mem
    rcases List.mem_cons.mp mem with same | other
    · exact OwfCommit.OpeningNativeControl.enable_ne_scratch _ same
    · obtain ⟨i,_,eq⟩ := List.mem_map.mp other
      exact OwfCommit.OpeningNativeControl.data_ne_enable (Fin.natAdd q i) eq
  · intro mem
    obtain ⟨i,_,eq⟩ := List.mem_map.mp mem
    exact OwfCommit.OpeningNativeControl.data_ne_scratch (Fin.natAdd q i) eq

private def pattern {q w : ℕ} (key : Bits w) : Bits (q+w+2) :=
  bits false (Fin.append (fun _ : Fin q => false) key)

/-- Toggle enable exactly where the saved binary register equals the static key. -/
def compare {q w : ℕ} (key : Bits w) : Word (q+w+2) :=
  OpeningNativeExchange.word (controls q w) (pattern key) (enableWire (q+w))
    (scratchWire (q+w)) (distinct q w)

theorem compare_length {q w : ℕ} (key : Bits w) :
    (compare (q := q) key).length ≤ 2*w+(w+1)^3 := by
  simpa only [compare,controls,List.length_map,List.length_finRange] using
    OpeningNativeExchange.word_length (controls q w) (pattern key) (enableWire (q+w))
      (scratchWire (q+w)) (distinct q w)

private theorem selected_bits {q w : ℕ} (x : Bits q) (key saved : Bits w) (b : Bool) :
    OpeningNativeExchange.selected (controls q w) (pattern key) (bits b (Fin.append x saved)) =
      decide (saved = key) := by
  apply Bool.eq_iff_iff.mpr
  simp only [OpeningNativeExchange.selected,List.all_eq_true,decide_eq_true_eq,beq_iff_eq]
  constructor
  · intro h
    funext i
    have atWire := h (savedWire q i) (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)
    simpa only [pattern,OpeningNativeControl.bits_data,Fin.append_right] using atWire
  · rintro rfl j hj
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
    simp only [pattern,OpeningNativeControl.bits_data,Fin.append_right]

private theorem compare_bits {q w : ℕ} (x : Bits q) (key saved : Bits w) (b : Bool) :
    OpeningNativeExchange.move (controls q w) (pattern key) (enableWire (q+w))
      (bits b (Fin.append x saved)) = bits (xor b (decide (saved = key))) (Fin.append x saved) := by
  rw [OpeningNativeExchange.move,selected_bits,OpeningNativeControl.bits_enable]
  funext k
  refine Fin.addCases (fun j => ?_) (fun j : Fin 2 => ?_) k
  · rw [Function.update_of_ne (OwfCommit.OpeningNativeControl.data_ne_enable j)]
    simp
  · fin_cases j
    · change Function.update _ (enableWire (q+w)) _ (enableWire (q+w)) = _
      simp
    · change Function.update _ (enableWire (q+w)) _ (scratchWire (q+w)) = _
      rw [Function.update_of_ne (OwfCommit.OpeningNativeControl.enable_ne_scratch _).symm]
      simp

noncomputable section
open scoped Classical

/-- Exact action on every column of the chosen saved-program sector. -/
theorem compare_initialized {q w : ℕ} (key saved : Bits w) (b : Bool) :
    run (compare (q := q) key) * ProverResponseLaw.insert (OwfCommit.AdaptiveInstructionLayer.coord q saved b) =
      ProverResponseLaw.insert (OwfCommit.AdaptiveInstructionLayer.coord q saved (xor b (decide (saved = key)))) := by
  ext j k : 1
  obtain ⟨x,rfl⟩ := (basis q).surjective k
  obtain ⟨y,rfl⟩ := (basis (q+w+2)).surjective j
  rw [OwfCommit.NativeResponseSectors.multiply_insert,OwfCommit.AdaptiveInstructionLayer.coord_at]
  simp only [compare,OpeningNativeExchange.entry,compare_bits,ProverResponseLaw.insert,
    OwfCommit.AdaptiveInstructionLayer.coord_at,(basis (q+w+2)).injective.eq_iff]

theorem compare_sector {q w : ℕ} (key saved : Bits w) :
    run (compare (q := q) key) * ProverResponseLaw.insert (sector q saved) =
      ProverResponseLaw.insert (OwfCommit.AdaptiveInstructionLayer.coord q saved (decide (saved = key))) := by
  simpa only [sector,Bool.false_xor] using compare_initialized (q := q) key saved false

end
end OwfCommit.AdaptiveInstructionSelectorCompare
