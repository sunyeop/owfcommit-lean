import OwfCommit.Circuits.Transcript.SlotsBase

/-!
# A bank of physically addressed transcript registers

The table equivalence covers all (n+1)^2 physical slots, including unused
padding. Its inverse implements a replacement without changing any other
slot. An XOR write at a fresh slot has precisely that replacement action.
-/
namespace OwfCommit.TranscriptCircuit

open SequentialSoundness (logSquaredRounds logSquaredRounds_le)
open FiniteGateSet (basis)
open UniformInverter (zeroBasis)
open TranscriptBridge.Terminal (Writer)
open TranscriptBuffer (Register start)
open CircuitClassical (mix)
open CircuitOracle (addBits add_bits)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

def slotDecode (B : ℕ) (u : Bits (B+2)) : Register B :=
  basis (B+2) (mix u ((basis _).symm (start B)))

theorem slotCode_decode (B : ℕ) (u : Bits (B+2)) :
    slotCode (slotDecode B u) = u := by
  rw [slotCode,slotDecode,Equiv.symm_apply_apply]
  funext k
  simp [mix]

theorem slotDecode_code {B : ℕ} (v : Register B) :
    slotDecode B (slotCode v) = v := by
  apply (basis (B+2)).symm.injective
  rw [slotDecode,Equiv.symm_apply_apply]
  funext k
  simp [mix,slotCode]

theorem slotDecode_zero (B : ℕ) : slotDecode B (fun _ => false) = start B := by
  rw [← slotCode_start B,slotDecode_code]

/-- Physical words and logical register tables are in bijection. -/
def slotTable (B n : ℕ) :
    Fin (2^((n+1)^2*(B+2))) ≃ (Fin ((n+1)^2) → Register B) where
  toFun a r := slotDecode B (fun j => (basis _).symm a (finProdFinEquiv (r,j)))
  invFun t := basis _ fun k =>
    slotCode (t (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2
  left_inv a := by
    apply (basis _).symm.injective
    rw [Equiv.symm_apply_apply]
    funext k
    obtain ⟨⟨r,j⟩,rfl⟩ := (@finProdFinEquiv ((n+1)^2) (B+2)).surjective k
    simp only [slotCode_decode,Equiv.symm_apply_apply]
  right_inv t := by
    funext r
    simp only [Equiv.symm_apply_apply]
    exact slotDecode_code _

theorem slotTable_zero (B n : ℕ) (r : Fin ((n+1)^2)) :
    slotTable B n (zeroBasis _) r = start B := by
  change slotDecode B (fun j => (basis _).symm (basis _ (fun _ => false))
    (finProdFinEquiv (r,j))) = start B
  rw [Equiv.symm_apply_apply,slotDecode_zero]

def slots (B n : ℕ) : SlotBank (Fin (logSquaredRounds n)) (2^((n+1)^2*(B+2))) B where
  blank := zeroBasis _
  get i a := slotTable B n a (slotIndex i)
  put i v a := (slotTable B n).symm (Function.update (slotTable B n a) (slotIndex i) v)
  get_blank i := slotTable_zero B n (slotIndex i)
  get_put i v a := by rw [Equiv.apply_symm_apply,Function.update_self]
  put_get i a := by rw [Function.update_eq_self,Equiv.symm_apply_apply]
  put_put i u v a := by rw [Equiv.apply_symm_apply,Function.update_idem]
  other i j v a ne := by
    have diff : slotIndex j ≠ slotIndex i :=
      fun eq => ne (Fin.castLE_injective (logSquaredRounds_le n) eq.symm)
    rw [Equiv.apply_symm_apply,Function.update_of_ne diff]

theorem slots_blank (B n : ℕ) : (slots B n).blank = zeroBasis ((n+1)^2*(B+2)) := rfl

theorem slots_blank_zero (B n : ℕ) : (slots B n).blank = 0 :=
  CoherentSimulationPad.zero _

theorem slots_get (B n : ℕ) (i : Fin (logSquaredRounds n)) (a : Fin (2^((n+1)^2*(B+2)))) :
    (slots B n).get i a = slotDecode B (fun j =>
      (basis _).symm a (finProdFinEquiv (slotIndex i,j))) := rfl

theorem slotTable_code (B n : ℕ) (a : Fin (2^((n+1)^2*(B+2)))) (r : Fin ((n+1)^2)) :
    slotCode (slotTable B n a r) =
      (fun j => (basis _).symm a (finProdFinEquiv (r,j))) :=
  slotCode_decode B _

theorem slotCode_injective (B : ℕ) : Function.Injective (slotCode (B := B)) :=
  Function.LeftInverse.injective (g := slotDecode B) (fun _ => slotDecode_code _)

/-- Even for a malformed query, the mask replaces an empty slot by
the literal circuit output. All other slots are left unchanged. -/
theorem mask_put (W : Writer) (B n : ℕ) (i : Fin (logSquaredRounds n)) (z : Message)
    (a : Fin (2^((n+1)^2*(B+2)))) (empty : (slots B n).get i a = start B) :
    addBits (mask W B n i z) a = (slots B n).put i (W.step B B z (start B)) a := by
  change slotTable B n a (slotIndex i) = start B at empty
  have clear := (congrArg (slotCode (B := B)) empty).trans (slotCode_start B)
  rw [slotTable_code] at clear
  obtain ⟨u,rfl⟩ := (basis _).surjective a
  rw [Equiv.symm_apply_apply] at clear
  apply (slotTable B n).injective
  change slotTable B n (addBits _ (basis _ u)) =
    slotTable B n ((slotTable B n).symm (Function.update (slotTable B n (basis _ u))
      (slotIndex i) (W.step B B z (start B))))
  rw [Equiv.apply_symm_apply,add_bits]
  funext r
  apply slotCode_injective B
  rw [slotTable_code,Equiv.symm_apply_apply]
  by_cases eq : r = slotIndex i
  · subst r
    rw [Function.update_self]
    funext j
    have zero : u (finProdFinEquiv (slotIndex i,j)) = false := congrFun clear j
    simp only [mask_at,ite_true,zero,Bool.false_xor]
  · rw [Function.update_of_ne eq,slotTable_code,Equiv.symm_apply_apply]
    funext j
    simp only [mask_at,ite_eq_right eq,Bool.xor_false]

theorem stores_slots (W : Writer) (B n : ℕ) (i : Fin (logSquaredRounds n)) :
    Stores (slots B n) i B (fun z => addBits (mask W B n i z)) := by
  intro q final fit a empty
  have e := mask_put W B n i q.encode a empty
  rw [W.step_final final fit] at e
  exact e

end
end OwfCommit.TranscriptCircuit
