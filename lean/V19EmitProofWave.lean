import V19EmitProofFair
import V19EmitProofMirror

/-! Addressed Fourier read at the binary pivot. The pivot is set to
one before a fair preparation of the tail. Only the tail controls
the row, then all target bits undergo the final Walsh transform. -/
namespace OwfCommit.V19EmitProofWave

open Matrix SimulatorCost V19DecodeProofWalk V19FiniteGateSet ClassicalInteraction
open V19HeavyParentInstrument V19EmitProofPulse V19EmitProofPorts
open V19EmitProofWalsh (Field wires ket)
open V19EmitProofRepeat (zero)
open V19EmitProofBank (bank)
open V19EmitProofEnabled (around)
open V19CHVIdealStrategy (want signedEffect)
open V19EmitProofFourier (fourier coefficient coefficient_walsh)
open scoped Classical Kronecker
noncomputable section
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

section
variable {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [Fintype C] {p : ℕ}

omit [Fintype B] in
theorem from_columns (e : B → A → Bits p) (f : C → A → Bits p) (l : Steps p) (T : Matrix C B ℂ)
    (h : ∀ a x, run l * ket (e x a) = ∑ y, T y x • ket (f y a)) :
    Moves l (ports (fun x => place (e x))) (ports (fun x => place (f x)))
      ((1:Matrix A A ℂ) ⊗ₖ T) := by
  unfold Moves
  ext i ⟨a,x⟩ : 1
  change (run l * ket (e x a)) i () = _
  rw [h,Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · apply Finset.sum_congr rfl
    intro y _
    simp only [Matrix.kroneckerMap_apply,Matrix.one_apply_eq,one_mul,
      Matrix.smul_apply,smul_eq_mul]
    rw [mul_comm]
    rfl
  · intro b _ ne
    simp [Matrix.one_apply_ne ne]

omit [Fintype C] in
theorem mix (H : Matrix C B ℂ) (f : B → Matrix A A ℂ) :
    ((1 : Matrix A A ℂ) ⊗ₖ H) * bank f =
      bank fun b => ∑ z, (H b z) • f z := by
  ext ⟨i,b⟩ j : 1
  rw [Matrix.mul_apply,Fintype.sum_prod_type,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [bank,Matrix.sum_apply]
  · intro z _ h
    simp [Matrix.one_apply_ne (Ne.symm h)]

variable {w : ℕ} (e : Bits (w+1) → A → Bits p) (a : Fin (w+1) → Fin p)
   (law : ∀ i, Field a (fun y => e y i))

include law in
theorem flip :
    Moves [stepOf (.x (a 0))] (place (e (zero _)))
      (place (e (Fin.cons true (zero _)))) 1 := by
  unfold Moves
  rw [Matrix.mul_one]
  ext i j : 1
  obtain ⟨x,rfl⟩ := (basis p).surjective i
  have on : Function.update (zero (w+1)) 0 true = Fin.cons true (zero w) := by
    funext z
    refine Fin.cases ?_ (fun l => ?_) z
    · simp
    · simp [V19EmitProofRepeat.zero]
  have act := law j (zero (w+1)) 0 true
  rw [on] at act
  simp only [run,Matrix.one_mul,step_forward,Matrix.mul_apply,place,ket,mul_ite,
    mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    x_entry,(basis p).injective.eq_iff,(law j).read,act]
  rfl

def weights (w : ℕ) : Matrix (Bits (w+1)) (Bits w) ℂ := fun y h => coefficient y h

include law in
theorem final :
    Moves (wires a) (ports (fun h => place (e (Fin.cons true h))))
      (ports fun y => place (e y)) ((1:Matrix A A ℂ) ⊗ₖ weights w) := by
  apply from_columns
  intro i h
  simp only [weights,coefficient_walsh]
  exact V19EmitProofWalsh.transform (law i) (Fin.cons true h)

end

variable {w d p : ℕ} {Q : Type} (P : Bits w → Program (Option (Bool × Q)) d)
local notation "D" => V19CHVFullSpaceNode.dim P
local notation "R" => V19CHVFullSpaceNode.rows P
local notation "Y" => Bits (w+1)

private theorem no_twist (h : Bits w) : want (zero (w+1)) h = false := by
  have aux (n : ℕ) (x : Bits n) : InteractiveHashing.innerProduct x (zero _) = false := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [InteractiveHashing.innerProduct]
      change xor (x 0 && false) (InteractiveHashing.innerProduct (Fin.tail x) (zero n)) = false
      rw [Bool.and_false,Bool.false_xor,ih]
  exact aux _ _

theorem signed (e : Y → Fin D → Bits p) (u v : Steps p)
    (a : ∀ h, let E := place (e (Fin.cons true h))
      Moves u E E (V19CHVFullSpaceNode.gate P h))
    (b : ∀ h, let E := place (e (Fin.cons true h))
      Moves v E E (V19EmitProofDiagonal.sign P (zero _) h)) :
    let E := ports fun h => place (e (Fin.cons true h))
    Moves (around u v) E E (Matrix.blockDiagonal (signedEffect R)) := by
  refine Moves.group ?_
  intro h
  have eq := V19EmitProofDiagonal.twist_factor P (zero _) h
  simp only [V19EmitProofFourier.twist,no_twist,V19EmitProofMoments.phase,Bool.false_eq_true,ite_false,one_smul] at eq
  rw [eq,Matrix.mul_assoc]
  exact ((a h).thenDo (b h)).thenDo ((a h).inverse (V19CHVFullSpaceNode.gate_cogram P h))

theorem amplitude :
    ((1:Operator D) ⊗ₖ weights w) *
      (Matrix.blockDiagonal (signedEffect R) * V19EmitProofBank.fair (Fin D) (Bits w)) =
      bank (fourier P) := by
  rw [V19EmitProofBank.fair,V19EmitProofBank.controlled,mix]
  apply congrArg bank
  funext y
  unfold fourier
  apply Finset.sum_congr rfl
  intro h _
  ext i j : 1
  simp only [weights,Matrix.smul_apply,Complex.real_smul,smul_eq_mul]

theorem complete (e : Y → Fin D → Bits p) (a : Fin (w+1) → Fin p)
    (law : ∀ i, Field a (fun y => e y i)) (u v : Steps p)
    (act : ∀ h, let E := place (e (Fin.cons true h))
      Moves u E E (V19CHVFullSpaceNode.gate P h))
    (phase : ∀ h, let E := place (e (Fin.cons true h))
      Moves v E E (V19EmitProofDiagonal.sign P (zero _) h)) :
    Moves ([stepOf (.x (a 0))] ++ wires (Fin.tail a) ++ around u v ++ wires a)
      (place (e (zero _))) (ports (fun y => place (e y))) (bank (fourier P)) := by
  have start := V19EmitProofFair.prepare (Equiv.refl (Bits w))
    (fun h => e (Fin.cons true h)) (Fin.tail a) (fun i => (law i).tail true)
  have enter := (flip e a law).thenDo start
  rw [Matrix.mul_one] at enter
  rw [← amplitude P]
  exact (enter.thenDo (signed P e u v act phase)).thenDo (final e a law)

end
end OwfCommit.V19EmitProofWave
