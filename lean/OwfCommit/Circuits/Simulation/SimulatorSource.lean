import OwfCommit.Circuits.Simulation.SimulatorJoint

/-!
# The statement register on physical and logical private inputs

For a positive private dimension the number of padding qubits increases
by exactly the public tag length. Append the tag at the low end, then
discard that register by summing over every low-bit string. The joint
state on all private and reference wires agrees with the source view.
-/
namespace OwfCommit.CircuitSimulatorSource

open ClassicalInteraction Matrix SequentialVerifier RewindCircuit
open CircuitSimulatorTrace (wires Realizes embed pad)
open scoped Kronecker

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

open private OwfCommit.CompiledViews.wrap OwfCommit.CompiledViews.sourceInstrument from OwfCommit.Simulation.CompiledViews

variable {d r : ℕ}

def act {a b : ℕ} (K : Rect a b) (ρ : JointOperator a r) : JointOperator b r :=
  (K ⊗ₖ (1 : Operator r)) * ρ * (K ⊗ₖ (1 : Operator r))ᴴ

theorem act_mul {a b c : ℕ} (K : Rect b c) (L : Rect a b) (ρ : JointOperator a r) :
    act (K * L) ρ = act K (act L ρ) := by
  have h : (K * L) ⊗ₖ (1 : Operator r) = (K ⊗ₖ (1 : Operator r)) * (L ⊗ₖ (1 : Operator r)) := by
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]
  simp only [act,h,Matrix.mul_assoc,Matrix.conjTranspose_mul]

theorem act_sum {a b : ℕ} {ι : Type} [Fintype ι] (K : Rect a b) (f : ι → JointOperator a r) :
    act K (∑ i, f i) = ∑ i, act K (f i) := by
  simp only [act,Matrix.mul_sum,Matrix.sum_mul]

theorem act_pad {a b : ℕ} {K : Rect (2^wires a) (2^wires b)} {L : Rect a b}
    (eq : K * pad a = pad b * L) (ρ : JointOperator a r) :
    act K (embed ρ) = embed (act L ρ) := by
  change act K (act (pad a) ρ) = act (pad b) (act L ρ)
  rw [← act_mul,eq,act_mul]

theorem wrap_branch {a b : ℕ} (C : OutputChannel.Channel b a) (J : Rect a b) (ok : Jᴴ * J = 1)
    (I : Private b) (ρ : JointOperator a r) :
    (OwfCommit.CompiledViews.wrap C J ok I).branch () ρ =
      ∑ j, act (C.kraus j) (I.branch () (act J ρ)) := by
  let K (i : Fin (I.rank ())) (j : Fin C.rank) := C.kraus j * I.kraus () i * J
  change (∑ k : Fin (I.rank () * C.rank), act (K (finProdFinEquiv.symm k).1
    (finProdFinEquiv.symm k).2) ρ) =
    ∑ j, act (C.kraus j) (∑ i, act (I.kraus () i) (act J ρ))
  rw [← finProdFinEquiv.sum_comp,Fintype.sum_prod_type,Finset.sum_comm]
  simp only [Equiv.symm_apply_apply,K,act_sum,act_mul]

variable (x : Message) (pos : 0 < d)

abbrev tagged (x : Message) (d : ℕ) := d * StatementRegister.width x

include pos in
theorem wire_count : wires (tagged x d) = wires d + (2*x.length+1) := by
  let n := wires (tagged x d)
  let t := 2*x.length+1
  have room : d * 2^t ≤ 2^n := by
    rw [show 2^t = StatementRegister.width x from (StatementRegister.width_eq_pow x).symm]
    exact Nat.le_pow_clog Nat.one_lt_two _
  have ht : t ≤ n := by
    apply (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp
    exact (Nat.le_mul_of_pos_left _ pos).trans room
  have rem : d ≤ 2^(n-t) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos t)
    rw [← pow_add,Nat.sub_add_cancel ht]
    exact room
  have lower : wires d ≤ n-t := Nat.clog_le_of_le_pow rem
  exact le_antisymm (by simpa only [tagged,wires,Nat.add_assoc] using
      StatementRegister.padded_clog_le x d) (by change wires d + t ≤ n; omega)

def axis (x : Message) (pos : 0 < d) :
    Fin (2^wires d) × Fin (StatementRegister.width x) ≃ Fin (2^wires (tagged x d)) :=
  finProdFinEquiv.trans (finCongr (by rw [wire_count x pos, pow_add, StatementRegister.width_eq_pow]))

theorem axis_pad (i : Fin d) (a : Fin (StatementRegister.width x)) :
    axis x pos (Fin.castLEEmb (Nat.le_pow_clog Nat.one_lt_two d) i,a) =
      Fin.castLEEmb (Nat.le_pow_clog Nat.one_lt_two (tagged x d)) (finProdFinEquiv (i,a)) :=
  Fin.ext rfl

def write (x : Message) (pos : 0 < d) : Rect (2^wires d) (2^wires (tagged x d)) :=
  fun i j => if i = axis x pos (j,StatementRegister.index x) then 1 else 0

theorem write_gram : (write x pos)ᴴ * write x pos = 1 := by
  ext i j : 1
  by_cases eq : i = j
  · subst j
    simp [write,Matrix.mul_apply,Matrix.conjTranspose_apply,mul_ite]
  · simp [write,Matrix.mul_apply,Matrix.conjTranspose_apply,mul_ite,
      Matrix.one_apply_ne eq,Ne.symm eq]

/-- The tag is prepared by appending zeros and applying X on the indicated
bits. The binary labels are those used by the register clock. -/
theorem write_entry (i : Fin (2^wires (tagged x d))) (j : Fin (2^wires d)) :
    write x pos i j =
      if i.val = SourceSimulator.prepareBits (SourceSimulator.tagBits x) j.val then 1 else 0 := by
  rw [write,SourceSimulator.prepareBits_pack]
  simp only [Fin.ext_iff]
  change (if i.val = (finProdFinEquiv (j,StatementRegister.index x)).val then _ else _) = _
  rw [StatementRegister.finProd_value]

def release (x : Message) (pos : 0 < d) :
    OutputChannel.Channel (2^wires (tagged x d)) (2^wires d) where
  rank := StatementRegister.width x
  kraus a i j := if j = axis x pos (i,a) then 1 else 0
  complete := by
    ext s t : 1
    obtain ⟨⟨a,i⟩,rfl⟩ := (axis x pos).surjective s
    obtain ⟨⟨b,j⟩,rfl⟩ := (axis x pos).surjective t
    simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Matrix.one_apply,Equiv.apply_eq_iff_eq,Prod.mk.injEq]
    simp only [apply_ite star,star_one,star_zero,ite_mul,one_mul,zero_mul,← ite_and]
    by_cases eq : a = b ∧ i = j
    · obtain ⟨rfl,rfl⟩ := eq
      simp [and_self,ite_and]
    · rw [ite_eq_right eq]
      apply Finset.sum_eq_zero
      intro z _
      apply Finset.sum_eq_zero
      intro u _
      split_ifs <;> first | rfl | grind

theorem write_pad :
    write x pos * pad d = pad (tagged x d) * CompiledViews.embed x d := by
  ext i j : 1
  let fit := Nat.le_pow_clog Nat.one_lt_two d
  change (∑ k, write x pos i k * (if k = Fin.castLEEmb fit j then 1 else 0)) =
    ∑ k, pad (tagged x d) i k * CompiledViews.embed x d k j
  simp only [CompiledViews.embed_entry,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,write,CompiledViews.statementIndex,axis_pad]
  rfl

theorem release_pad (a : Fin (StatementRegister.width x)) :
    (release x pos).kraus a * pad (tagged x d) =
      pad d * (OutputChannel.discard d (StatementRegister.width x)).kraus a := by
  ext i j : 1
  let fit := Nat.le_pow_clog Nat.one_lt_two d
  obtain ⟨⟨y,z⟩,rfl⟩ := finProdFinEquiv.surjective j
  change (∑ t, (if t = axis x pos (i,a) then (1 : ℂ) else 0) *
    (if t = Fin.castLEEmb (Nat.le_pow_clog Nat.one_lt_two (tagged x d))
      (finProdFinEquiv (y,z)) then 1 else 0)) =
    ∑ t, (if i = Fin.castLEEmb fit t then 1 else 0) *
      (if finProdFinEquiv (y,z) = finProdFinEquiv (t,a) then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    ← axis_pad x pos,Equiv.apply_eq_iff_eq,Prod.mk.injEq]
  by_cases eq : z = a
  · simp [eq,eq_comm]
  · simp [eq]

def present (x : Message) (d : ℕ) (B : Private (2^wires (tagged x d))) :
    Private (2^wires d) :=
  if h : 0 < d then OwfCommit.CompiledViews.wrap (release x h) (write x h) (write_gram x h) B
  else SequentialVerifier.identity _

theorem present_exact {B : Private (2^wires (tagged x d))} {I : Private (tagged x d)}
    (good : Realizes B I) :
    Realizes (present x d B) (OwfCommit.CompiledViews.sourceInstrument x d I) := by
  intro r ρ
  by_cases h : 0 < d
  · rw [present,dite_eq_left h,wrap_branch,OwfCommit.CompiledViews.sourceInstrument,wrap_branch,
      act_pad (write_pad x h),good]
    change (∑ a : Fin (StatementRegister.width x),
      act ((release x h).kraus a) (embed (I.branch () (act (CompiledViews.embed x d) ρ)))) =
      act (pad d) (∑ a : Fin (StatementRegister.width x),
        act ((OutputChannel.discard d (StatementRegister.width x)).kraus a)
          (I.branch () (act (CompiledViews.embed x d) ρ)))
    rw [act_sum]
    exact Finset.sum_congr rfl fun a _ => act_pad (release_pad x h a) _
  · rw [present,dite_eq_right h,identity_branch]
    have e : d = 0 := by omega
    subst d
    congr 1
    exact Subsingleton.elim _ _

end
end OwfCommit.CircuitSimulatorSource
