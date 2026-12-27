import OwfCommit.Circuits.GateLists.Classical

/-!
# X-gate writers commute with bitwise translations

Conjugating the entire word by any bitwise XOR leaves every X instruction
unchanged. This lifts the clean-column result to a permutation of every
basis vector without repeating the wire-position calculations.
-/
namespace OwfCommit.CircuitClassical

open FiniteGateSet (basis stepOf x_entry)
open UniformInverter (zeroBasis)
open VerifierInputWalk (Steps)
open SimulatorCoinsInitWord (write putX write_cons)
open CircuitBasis (prepare prepare_entry input input_desc)
open SimulatorCost (run)
open Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000

variable {q : ℕ}

def mix (u v : Bits q) : Bits q := fun i => u i ^^ v i

theorem mix_involutive (u : Bits q) : Function.Involutive (mix u) := by
  intro v
  funext i
  simp [mix]

theorem mix_comm (u v : Bits q) : mix u v = mix v u := by
  funext i
  exact Bool.xor_comm _ _

private theorem commute (u v : Bits q) (i : Fin q) :
    Function.update (mix u v) i (!(mix u v i)) =
      mix u (Function.update v i (!v i)) := by
  funext j
  by_cases e : j = i
  · subst j
    simp only [Function.update_self,mix]
    cases u i <;> cases v i <;> rfl
  · simp only [Function.update_of_ne e,mix]

private theorem toggle (rest : Steps q) (i : Fin q) (v : Bits q) (j : Fin (2^q)) :
    run (stepOf (.x i) false :: rest) j (basis q v) =
      run rest j (basis q (Function.update v i (!v i))) := by
  rw [run,Matrix.mul_apply,← (basis q).sum_comp]
  simp [x_entry,mul_ite]

theorem write_mix (u v w : Bits q) (p : ℕ) (l : Message) :
    run (write q p l) (basis q (mix u v)) (basis q (mix u w)) =
      run (write q p l) (basis q v) (basis q w) := by
  induction l generalizing w p with
  | nil =>
    simp [write,run,Matrix.one_apply,(mix_involutive u).injective.eq_iff]
  | cons a l ih =>
    rw [write_cons]
    cases a with
    | false => exact ih w (p+1)
    | true =>
      by_cases t : p < q
      · simp only [ite_true,putX,dite_eq_left t,List.singleton_append]
        rw [toggle,toggle,commute,ih]
      · simp only [ite_true,putX,dite_eq_right t,List.nil_append]
        exact ih w (p+1)

/-- Translation by the basis string indexed by i. -/
def shift (q : ℕ) (i : Fin (2^q)) : Equiv.Perm (Fin (2^q)) :=
  (basis q).permCongr ((mix_involutive ((basis q).symm i)).toPerm _)

theorem shift_eq (i j : Fin (2^q)) :
    shift q i j = basis q (mix ((basis q).symm i) ((basis q).symm j)) := rfl

theorem shift_comm (i j : Fin (2^q)) : shift q i j = shift q j i := by
  rw [shift_eq,shift_eq,mix_comm]

theorem shift_zero (i : Fin (2^q)) : shift q i (zeroBasis q) = i := by
  have id' : mix ((basis q).symm i) (fun _ => false) = (basis q).symm i := by
    funext k
    simp [mix]
  rw [shift_eq,zeroBasis,Equiv.symm_apply_apply,id',Equiv.apply_symm_apply]

theorem shift_shift (i j : Fin (2^q)) : shift q i (shift q i j) = j := by
  rw [shift_eq,shift_eq,Equiv.symm_apply_apply,mix_involutive,Equiv.apply_symm_apply]

theorem write_shift (d i j : Fin (2^q)) (p : ℕ) (l : Message) :
    run (write q p l) (shift q d i) (shift q d j) = run (write q p l) i j := by
  simpa only [shift_eq,Equiv.apply_symm_apply] using
    write_mix ((basis q).symm d) ((basis q).symm i) ((basis q).symm j) p l

variable (f : Message → Message) (c : ℕ → ℕ) (n : ℕ) (x : Bits n)

def translation : Equiv.Perm (Fin (2^data c n)) := shift (data c n) (slot f c n x)

def xorGate : Operator (2^data c n) :=
  fun j i => if j = translation f c n x i then 1 else 0

theorem issued_eq : run (issued f c n x) = xorGate f c n x := by
  ext j i : 1
  obtain ⟨k,rfl⟩ := (shift (data c n) i).surjective j
  have same : run (issued f c n x) (shift _ i k) (shift _ i (zeroBasis _)) =
      run (issued f c n x) k (zeroBasis _) :=
    write_shift i k (zeroBasis _) 0 (List.ofFn (output f c n x))
  rw [shift_zero] at same
  rw [same,xorGate,translation,shift_comm (slot f c n x) i]
  simp only [(shift (data c n) i).injective.eq_iff]
  exact prepare_entry 0 0 (output f c n x) k

theorem xorGate_sq : xorGate f c n x * xorGate f c n x = 1 := by
  ext j i : 1
  simp [Matrix.mul_apply,xorGate,mul_ite,translation,shift_shift,Matrix.one_apply]

private theorem of_mix {m : ℕ} (a b : Bits m) :
    List.ofFn (mix a b) = List.zipWith (· ^^ ·) (List.ofFn a) (List.ofFn b) := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [List.ofFn_succ]
    exact congrArg (List.cons (a 0 ^^ b 0)) (ih (fun i => a i.succ) (fun i => b i.succ))

def field {m : ℕ} (z : Bits m) : Fin (2^(0+(m+0))) := input 0 0 z (zeroBasis 0)

theorem field_desc {m : ℕ} (z : Bits m) :
    List.ofFn ((basis _).symm (field z)) = List.ofFn z := by
  rw [field,input_desc]
  simp

theorem translation_field (z : Bits (c n+1)) :
    translation f c n x (field z) = field (mix z (output f c n x)) := by
  apply (basis _).symm.injective
  apply List.ofFn_injective
  rw [translation,shift_comm,shift_eq,Equiv.symm_apply_apply,of_mix,field_desc,slot_desc,
    field_desc,of_mix]

end
end OwfCommit.CircuitClassical
