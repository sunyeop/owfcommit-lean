import OwfCommit.Extraction.CHV.DiscreteCut
import OwfCommit.Arguments.Permutations.PermutationSampling

/-! An exact rational coin for a normalized projection. The unused
points in the dyadic register are marked as failures. They scale the
Gram and its numerator together, so the normalized column is unchanged. -/
namespace OwfCommit.RowSynthesisCoin
open private OwfCommit.PermutationSampling.padded_le_twice from OwfCommit.Arguments.Permutations.PermutationSampling

structure Coin where
  flips : ℕ
  total : ℕ
  positive : 0 < flips
  twice : 2 * flips ≤ total

namespace Coin
variable (c : Coin)

def bits := Nat.clog 2 c.total
def slots := 2^c.bits
theorem lo : c.total ≤ c.slots := Nat.le_pow_clog (by decide) _
theorem pos : 0 < c.total := by have := c.positive; have := c.twice; omega
theorem cap : c.slots ≤ 2*c.total := OwfCommit.PermutationSampling.padded_le_twice c.pos

def size : Option Bool → ℕ
  | none => c.slots - c.total
  | some true => c.flips
  | some false => c.total - c.flips

abbrev Ticket := Σ t, Fin (c.size t)

instance : Nonempty c.Ticket := ⟨⟨some true,⟨0,c.positive⟩⟩⟩

theorem card : Fintype.card c.Ticket = c.slots := by
  rw [Fintype.card_sigma,Fintype.sum_option,Fintype.sum_bool]
  erw [Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
  simp only [size]
  have := c.lo
  have := c.twice
  omega

def rank : c.Ticket → Fin c.slots
  | ⟨some true,i⟩ => ⟨i.val, by have h : i.val < c.flips := i.isLt; have := c.twice; have := c.lo; omega⟩
  | ⟨some false,i⟩ => ⟨c.flips+i.val, by
    have h : i.val < c.total-c.flips := i.isLt
    have := c.lo
    omega⟩
  | ⟨none,i⟩ => ⟨c.total+i.val, by have h : i.val < c.slots-c.total := i.isLt; omega⟩

def decode (z : Fin c.slots) : Option Bool :=
  if z.val < c.flips then some true else if z.val < c.total then some false else none

theorem decode_rank (t : c.Ticket) : c.decode (c.rank t) = t.1 := by
  have := c.twice
  rcases t with ⟨_ | (_ | _),i⟩
  · simp only [decode,rank]
    erw [ite_eq_right (show ¬c.total+i.val < c.flips by omega),
      ite_eq_right (show ¬c.total+i.val < c.total by omega)]
  · have h : i.val < c.total-c.flips := i.isLt
    simp only [decode,rank]
    erw [ite_eq_right (show ¬c.flips+i.val < c.flips by omega),
      ite_eq_left (show c.flips+i.val < c.total by omega)]
  · have h : i.val < c.flips := i.isLt
    simp only [decode,rank]
    exact ite_eq_left h

theorem injective : Function.Injective c.rank := by
  rintro ⟨a,i⟩ ⟨b,j⟩ eq
  have same : a = b := (c.decode_rank ⟨a,i⟩).symm.trans
    ((congrArg c.decode eq).trans (c.decode_rank ⟨b,j⟩))
  subst b
  have e := congrArg Fin.val eq
  have ij : i = j := by
    apply Fin.ext
    rcases a with _ | (_ | _) <;> simp only [rank] at e <;> omega
  rw [ij]

noncomputable def serial : c.Ticket ≃ Fin c.slots :=
  Equiv.ofBijective c.rank ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨c.injective,c.card.trans (Fintype.card_fin _).symm⟩)

noncomputable section

def η : ℝ := c.flips / (c.total:ℝ)
def mass : ℝ := c.total / (c.slots:ℝ)

theorem η_pos : 0 < c.η := by
  have := c.pos
  have := c.positive
  unfold η
  positivity

theorem η_le : c.η ≤ 1/2 := by
  have hp : (0:ℝ) < c.total := by exact_mod_cast c.pos
  rw [η,div_le_div_iff₀ hp (by norm_num),one_mul,mul_comm]
  exact_mod_cast c.twice

theorem mass_ge : 1/2 ≤ c.mass := by
  have hp : (0:ℝ) < c.slots := by exact_mod_cast c.pos.trans_le c.lo
  rw [mass,div_le_div_iff₀ (by norm_num) hp,one_mul,mul_comm (c.total:ℝ)]
  exact_mod_cast c.cap

theorem mass_pos : 0 < c.mass := lt_of_lt_of_le (by norm_num) c.mass_ge

theorem prob_size (b : Bool) :
    (c.size (some b) : ℝ) = c.total * (if b then c.η else 1-c.η) := by
  have hp : (0:ℝ) < c.total := by exact_mod_cast c.pos
  have e : (c.total : ℝ) * c.η = c.flips := by rw [η,mul_div_cancel₀ _ hp.ne']
  cases b
  · rw [size,Nat.cast_sub (by have := c.twice; omega)]
    simp [mul_sub,e]
  · exact e.symm

theorem size_pos (b : Bool) : 0 < c.size (some b) := by
  have := c.twice
  have := c.positive
  cases b <;> simp only [size] <;> omega

end
end Coin

variable (cfg : CHVDiscreteCut.Parameters) {q : ℕ} (hq : 0 < q)

theorem ratio :
    cfg.coin = (cfg.coin.num.natAbs:ℚ) / cfg.coin.den := by
  have h := (Rat.num_pos.mpr cfg.positive).le
  rw [← Int.cast_natCast, Int.natAbs_of_nonneg h, Rat.num_div_den]

def calibrated (q : ℕ) (hq : 0 < q) : Coin where
  flips := cfg.coin.num.natAbs
  total := cfg.coin.den * q
  positive := Int.natAbs_pos.mpr (Rat.num_pos.mpr cfg.positive).ne'
  twice := by
    have two : cfg.coin ≤ 1/2 := by linarith [cfg.small]
    have p : (0:ℚ) < cfg.coin.den := by exact_mod_cast cfg.coin.den_pos
    rw [ratio cfg,div_le_div_iff₀ p (by norm_num),one_mul,mul_comm] at two
    exact (show 2*cfg.coin.num.natAbs ≤ cfg.coin.den by exact_mod_cast two).trans
      (Nat.le_mul_of_pos_right _ hq)

theorem calibrated_η :
    (calibrated cfg q hq).η = (cfg.coin:ℝ) / q := by
  have r := congrArg (fun x : ℚ => (x : ℝ)) (ratio cfg)
  simp only [Rat.cast_div,Rat.cast_natCast] at r
  rw [Coin.η,r]
  simp only [calibrated,Nat.cast_mul,div_eq_mul_inv,mul_inv]
  ring

end OwfCommit.RowSynthesisCoin
