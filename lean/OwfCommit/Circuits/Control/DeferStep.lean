import OwfCommit.Circuits.AdaptiveControl.AdaptiveInstructionLayer

/-!
# Deferring one measurement or classical control

The first q qubits are data, the next s are a write-once classical
history (including temporary NAND results), and the last two are a
reusable enable and clean scratch. A saved bit can control an arbitrary
finite gate word. Measurements are in the computational basis.

The compiler emits ordinary X, CNOT, Toffoli, H and T gates and their
adjoints. No operation is indexed by the set of possible histories.
-/
namespace OwfCommit.CircuitDefer

open Matrix SimulatorCost FiniteGateSet
open OpeningControlledGate (Word)
open OpeningNativeControl (bits dataWire encoding)
open AdaptiveInstructionLayer (savedWire sector)
open CHVStartupWirePadding (padWord)
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

open private OwfCommit.AdaptiveInstructionLayer.block
  OwfCommit.AdaptiveInstructionLayer.block_initialized
  OwfCommit.AdaptiveInstructionLayer.block_length
  OwfCommit.AdaptiveInstructionLayer.coord_at
  OwfCommit.AdaptiveInstructionLayer.programCoord
  OwfCommit.AdaptiveInstructionLayer.padding_initialized from OwfCommit.Circuits.AdaptiveControl.AdaptiveInstructionLayer
open private OwfCommit.NativeResponseSectors.multiply_insert from OwfCommit.Extraction.NativeResponseSectors
open private OwfCommit.OpeningNativeControl.bits_update from OwfCommit.Opening.OpeningNativeControl
open private OwfCommit.NPLocalResponse.insert_comp from OwfCommit.Arguments.Provers.LocalResponse

variable {q s : ℕ}

/-- The source of one newly written bit. NAND allows equal inputs. -/
inductive Source (q s : ℕ) (j : Fin s) where
  | measure (i : Fin q)
  | nand (a b : Fin s) (ha : a ≠ j) (hb : b ≠ j)

/-- Conditional gates may depend on any earlier measurement or NAND bit.
A missing guard denotes an unconditional word. -/
inductive Op (q s : ℕ) where
  | gates (guard : Option (Fin s)) (code : Word q)
  | save (j : Fin s) (source : Source q s j)

def enabled (h : Bits s) (c : Option (Fin s)) (w : Word q) : Word q :=
  if c.elim true h then w else []

def switch (c : Option (Fin s)) (w : Word q) : Word (q+s+2) :=
  match c with
  | none => padWord 2 (padWord s w)
  | some j => OwfCommit.AdaptiveInstructionLayer.block j w

theorem switch_length (c : Option (Fin s)) (w : Word q) :
    (switch c w).length ≤ 66*w.length := by
  cases c with
  | none => simp only [switch,CHVStartupWirePadding.padWord_length]; omega
  | some j => exact OwfCommit.AdaptiveInstructionLayer.block_length j w

abbrev live (s : ℕ) (i : Fin q) : Fin (q+s+2) := dataWire (Fin.castAdd s i)

private theorem live_ne_saved (i : Fin q) (j : Fin s) : live s i ≠ savedWire q j := by
  intro h
  have a := congrArg Fin.val h
  change i.val = q + j.val at a
  omega

private theorem saved_ne (q : ℕ) {a b : Fin s} (h : a ≠ b) : savedWire q a ≠ savedWire q b := by
  intro same
  exact h (Fin.ext (Nat.add_left_cancel (congrArg Fin.val same)))

def copy (i : Fin q) (j : Fin s) : Word (q+s+2) :=
  [stepOf (.cnot (live s i) (savedWire q j) (live_ne_saved i j))]

def flip (q : ℕ) (j : Fin s) : Word (q+s+2) :=
  [stepOf (.x (savedWire q j))]

def conjunction (q : ℕ) (a b j : Fin s) (ha : a ≠ j) (hb : b ≠ j) : Word (q+s+2) :=
  if same : a = b then [stepOf (.cnot (savedWire q a) (savedWire q j) (saved_ne q ha))]
  else [stepOf (.toffoli (savedWire q a) (savedWire q b) (savedWire q j)
    (saved_ne q same) (saved_ne q ha) (saved_ne q hb))]

def Source.emit {j : Fin s} : Source q s j → Word (q+s+2)
  | .measure i => copy i j
  | .nand a b ha hb => conjunction q a b j ha hb ++ flip q j

def Op.emit : Op q s → Word (q+s+2)
  | .gates c w => switch c w
  | .save _ src => src.emit

/-- Count one source instruction for a measurement or NAND, and one per
gate in a word, including every classically disabled gate. -/
def Op.cost : Op q s → ℕ
  | .gates _ w => w.length
  | .save _ _ => 1

theorem Op.emit_length (a : Op q s) : a.emit.length ≤ 66*a.cost := by
  cases a with
  | gates c w => exact switch_length c w
  | save j src =>
    cases src with
    | measure i => simp [emit,Source.emit,copy,cost]
    | nand a b ha hb =>
      by_cases h : a = b <;> simp [emit,Source.emit,conjunction,h,flip,cost]

noncomputable section

abbrev E (q : ℕ) (p : Bits s) : RewindCircuit.Rect (2^q) (2^(q+s+2)) :=
  ProverResponseLaw.insert (sector q p)

theorem sector_basis (p : Bits s) (x : Bits q) :
    sector q p (basis q x) = basis (q+s+2) (bits false (Fin.append x p)) :=
  OwfCommit.AdaptiveInstructionLayer.coord_at p false x

/-- Each record value has disjoint computational basis support. -/
theorem sector_pair (p h : Bits s) (i j : Fin (2^q)) (same : sector q p i = sector q h j) :
    p = h ∧ i = j := by
  obtain ⟨x,rfl⟩ := (basis q).surjective i
  obtain ⟨y,rfl⟩ := (basis q).surjective j
  rw [sector_basis,sector_basis] at same
  have eq := (basis (q+s+2)).injective same
  have ph : p = h := by
    funext k
    simpa only [savedWire,OpeningNativeControl.bits_data,Fin.append_right]
      using congrFun eq (savedWire q k)
  subst h
  exact ⟨rfl,(sector q p).injective (by rwa [sector_basis,sector_basis])⟩

theorem orthogonal (q : ℕ) (p h : Bits s) :
    (E q p)ᴴ * E q h = if p = h then 1 else 0 := by
  ext i j : 1
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem (sector q p i) (Finset.mem_univ _)]
  · have eq : sector q p i = sector q h j ↔ p = h ∧ i = j :=
      ⟨sector_pair _ _ _ _,by rintro ⟨rfl,rfl⟩; rfl⟩
    by_cases z : p = h
    · subst h
      simp [E,ProverResponseLaw.insert,Matrix.conjTranspose_apply,Matrix.one_apply,
        (sector q p).injective.eq_iff]
    · simp [E,ProverResponseLaw.insert,Matrix.conjTranspose_apply,z,eq]
  · intro y _ hy
    simp [E,ProverResponseLaw.insert,Matrix.conjTranspose_apply,hy]

private theorem clean (q : ℕ) :
    encoding (q := q) false =
      OwfCommit.AdaptiveInstructionLayer.programCoord q (fun _ : Fin 2 => false) := by
  apply Function.Embedding.ext
  intro i
  obtain ⟨x,rfl⟩ := (basis q).surjective i
  change encoding false (basis q x) =
    CHVStartupWirePadding.pairBasis q 2 (basis q x,basis 2 (fun _ => false))
  rw [OpeningNativeControl.encoding_at,CHVStartupWirePadding.pairBasis_apply,
    Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  apply congrArg (basis (q+2))
  funext a
  refine Fin.addCases (fun k => ?_) (fun k => ?_) a
  · rw [Fin.append_left]
    exact OpeningNativeControl.bits_data _ _ _
  · rw [Fin.append_right]
    simp [bits]

theorem switch_on (c : Option (Fin s)) (w : Word q) (p : Bits s) :
    run (switch c w) * E q p = E q p * run (enabled p c w) := by
  cases c with
  | some j => exact OwfCommit.AdaptiveInstructionLayer.block_initialized j w p
  | none =>
    let f := OwfCommit.AdaptiveInstructionLayer.programCoord q p
    let z := encoding (q := q+s) false
    change run (padWord 2 (padWord s w)) * ProverResponseLaw.insert (f.trans z) =
      ProverResponseLaw.insert (f.trans z) * run w
    unfold z f
    rw [← OwfCommit.NPLocalResponse.insert_comp,clean,← Matrix.mul_assoc,
      OwfCommit.AdaptiveInstructionLayer.padding_initialized,Matrix.mul_assoc,
      OwfCommit.AdaptiveInstructionLayer.padding_initialized,Matrix.mul_assoc]

private theorem saved_update (x : Bits q) (p : Bits s) (j : Fin s) (v : Bool) :
    Function.update (bits false (Fin.append x p)) (savedWire q j) v =
      bits false (Fin.append x (Function.update p j v)) := by
  rw [savedWire,OwfCommit.OpeningNativeControl.bits_update]
  apply congrArg (bits false)
  funext a
  refine Fin.addCases (fun k => ?_) (fun k => ?_) a
  · have ne : Fin.castAdd s k ≠ Fin.natAdd q j := by
      intro e
      have h := congrArg Fin.val e
      change k.val = q + j.val at h
      omega
    rw [Function.update_of_ne ne,Fin.append_left,Fin.append_left]
  · by_cases h : k = j
    · subst k
      rw [Function.update_self,Fin.append_right,Function.update_self]
    · have ne : Fin.natAdd q k ≠ Fin.natAdd q j :=
        fun e => h (Fin.ext (Nat.add_left_cancel (congrArg Fin.val e)))
      rw [Function.update_of_ne ne,Fin.append_right,Fin.append_right,Function.update_of_ne h]

private theorem saved_bit (x : Bits q) (p : Bits s) (j : Fin s) :
    bits false (Fin.append x p) (savedWire q j) = p j := by
  rw [savedWire,OpeningNativeControl.bits_data,Fin.append_right]

private theorem flip_on (q : ℕ) (j : Fin s) (p : Bits s) :
    run (flip q j) * E q p = E q (Function.update p j (!p j)) := by
  ext i k : 1
  obtain ⟨x,rfl⟩ := (basis q).surjective k
  obtain ⟨y,rfl⟩ := (basis (q+s+2)).surjective i
  rw [OwfCommit.NativeResponseSectors.multiply_insert,sector_basis]
  simp only [flip,run,Matrix.one_mul,step_forward,x_entry,saved_bit,saved_update,
    E,ProverResponseLaw.insert,sector_basis,(basis (q+s+2)).injective.eq_iff]

private theorem and_on (q : ℕ) (a b j : Fin s) (ha : a ≠ j) (hb : b ≠ j) (p : Bits s) :
    run (conjunction q a b j ha hb) * E q p =
      E q (Function.update p j (xor (p j) (p a && p b))) := by
  ext i k : 1
  obtain ⟨x,rfl⟩ := (basis q).surjective k
  obtain ⟨y,rfl⟩ := (basis (q+s+2)).surjective i
  rw [OwfCommit.NativeResponseSectors.multiply_insert,sector_basis]
  by_cases same : a = b
  · subst b
    simp only [conjunction,dite_true,run,Matrix.one_mul,step_forward,cnot_entry,
      saved_bit,saved_update,E,ProverResponseLaw.insert,sector_basis,
      (basis (q+s+2)).injective.eq_iff,Bool.and_self]
  · simp only [conjunction,dite_eq_right same,run,Matrix.one_mul,step_forward,toffoli_entry,
      saved_bit,saved_update,E,ProverResponseLaw.insert,sector_basis,(basis (q+s+2)).injective.eq_iff]

/-- The projected data column itself, without normalization or division. -/
def projection (i : Fin q) (b : Bool) : Operator (2^q) :=
  Matrix.diagonal fun j => if (basis q).symm j i = b then 1 else 0

/-- A NAND is a deterministic classical branch. A measurement branches
on the two computational basis projectors. -/
def Source.effect {j : Fin s} (p : Bits s) (b : Bool) : Source q s j → Operator (2^q)
  | .measure i => projection i b
  | .nand a c _ _ => if b = !(p a && p c) then 1 else 0

private theorem copy_on (i : Fin q) (j : Fin s) (p : Bits s) (fresh : p j = false) :
    run (copy i j) * E q p =
      E q (Function.update p j false) * projection i false +
      E q (Function.update p j true) * projection i true := by
  ext y k : 1
  obtain ⟨x,rfl⟩ := (basis q).surjective k
  obtain ⟨z,rfl⟩ := (basis (q+s+2)).surjective y
  rw [OwfCommit.NativeResponseSectors.multiply_insert,sector_basis,Matrix.add_apply,
    projection,projection,Matrix.mul_diagonal,Matrix.mul_diagonal]
  have atWire : bits false (Fin.append x p) (live s i) = x i := by
    rw [live,OpeningNativeControl.bits_data,Fin.append_left]
  cases h : x i <;>
    simp only [copy,run,Matrix.one_mul,step_forward,cnot_entry,saved_bit,atWire,fresh,h,
      Bool.false_xor,saved_update,E,ProverResponseLaw.insert,sector_basis,
      (basis (q+s+2)).injective.eq_iff,Equiv.symm_apply_apply,Bool.false_eq_true,
      Bool.true_eq_false,ite_true,ite_false,mul_one,mul_zero,zero_add,add_zero]

theorem Source.on_fresh {j : Fin s} (a : Source q s j) (p : Bits s) (fresh : p j = false) :
    run a.emit * E q p =
      E q (Function.update p j false) * a.effect p false +
      E q (Function.update p j true) * a.effect p true := by
  cases a with
  | measure i => exact copy_on i j p fresh
  | nand a b ha hb =>
    rw [Source.emit,run_append,Matrix.mul_assoc,and_on,flip_on,Function.update_self,
      Function.update_idem]
    cases v : p a && p b <;> simp [Source.effect,fresh,v]

end
end OwfCommit.CircuitDefer
