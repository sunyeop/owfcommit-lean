import OwfCommit.Simulation.Randomness.InitWord
import OwfCommit.Simulation.Randomness.InitColumn
import OwfCommit.Arguments.Graph.ProverResponseLaw

/-! Physical preparation of public data and one uniform draw register.
All columns of a private input embedding are treated at once, so the
identity also applies to arbitrary superpositions of the input columns. -/
namespace OwfCommit.SimulatorCoinsInit

open Matrix SimulatorCost FiniteGateSet
open VerifierInputWalk (Steps)
open PhysicalGateSupport (stepBlockCheck)
open SimulatorCoinsInitWord (write draw write_cons draw_succ putX putH)
open SimulatorCoinsInitColumn (blank x_step h_step)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

def init (q b : ℕ) (header : List Bool) (c : ℕ) : Steps q :=
  write q b header ++ draw q (b + header.length) c

variable {q b d c : ℕ} {header : List Bool}

theorem blockCheck (d : ℕ) (low : 2 ≤ b) :
    (init q b header c).all (stepBlockCheck (d*2^(q-2))) = true := by
  rw [init,List.all_append,SimulatorCoinsInitWord.write_low d header low,
    SimulatorCoinsInitWord.draw_low d c (by omega)]
  rfl

theorem length_le : (init q b header c).length ≤ header.length + c := by
  rw [init,List.length_append]
  exact Nat.add_le_add (SimulatorCoinsInitWord.write_length _) (SimulatorCoinsInitWord.draw_length _)

private theorem write_first (x : Bool) (v : Bits q) (i : Fin q) (zero : v i = false)
    (rest : Steps q) (a : Fin (2^q)) :
    run ((if x then putX q i.val else []) ++ rest) a (basis q v) =
      run rest a (basis q (Function.update v i x)) := by
  cases x with
  | false =>
    have same : Function.update v i false = v := by rw [← zero]; simp
    rw [same]
    rfl
  | true =>
    simp only [ite_true,putX,dite_eq_left i.isLt,List.singleton_append]
    exact x_step rest i v zero a

private theorem write_column (v : Bits q) (pre w tail : List Bool)
    (shape : List.ofFn v = pre ++ List.replicate w.length false ++ tail) :
    ∃ u : Bits q, List.ofFn u = pre ++ w ++ tail ∧
      ∀ (rest : Steps q) (a : Fin (2^q)),
        run (write q pre.length w ++ rest) a (basis q v) = run rest a (basis q u) := by
  induction w generalizing pre v with
  | nil => exact ⟨v,shape,fun _ _ => rfl⟩
  | cons x w ih =>
    have eq : List.ofFn v = pre ++ false :: (List.replicate w.length false ++ tail) := by
      simpa only [List.length_cons,List.replicate_succ,List.append_assoc,List.cons_append] using shape
    obtain ⟨i,addr,zero,placed⟩ := blank v _ _ eq
    have more : List.ofFn (Function.update v i x) =
        (pre ++ [x]) ++ List.replicate w.length false ++ tail := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using placed x
    obtain ⟨u,last,next⟩ := ih (pre := pre ++ [x]) (v := Function.update v i x) more
    refine ⟨u,by simpa only [List.append_assoc,List.cons_append,List.nil_append] using last,?_⟩
    intro rest a
    have first := write_first x v i zero (write q (pre.length+1) w ++ rest) a
    rw [addr] at first
    rw [write_cons,List.append_assoc,first]
    simpa only [List.length_append,List.length_singleton] using next rest a

private theorem draw_column (v : Bits q) (pre tail : List Bool) (c : ℕ)
    (shape : List.ofFn v = pre ++ List.replicate c false ++ tail) (a : Fin (2^q)) :
    run (draw q pre.length c) a (basis q v) =
      ∑ x : Bits c, invSqrtTwo^c *
        (if List.ofFn ((basis q).symm a) = pre ++ List.ofFn x ++ tail then 1 else 0) := by
  induction c generalizing pre v with
  | zero =>
    have h : List.ofFn v = pre ++ tail := by simpa using shape
    rw [Fintype.sum_unique]
    simp [draw,run,Matrix.one_apply,← h,List.ofFn_inj,Equiv.symm_apply_eq]
  | succ c ih =>
    have eq : List.ofFn v = pre ++ false :: (List.replicate c false ++ tail) := by
      simpa only [List.replicate_succ,List.append_assoc,List.cons_append] using shape
    obtain ⟨i,addr,zero,placed⟩ := blank v _ _ eq
    have first : putH q pre.length = [stepOf (.h i) false] := by
      rw [← addr,putH,dite_eq_left i.isLt]
    rw [draw_succ,first,List.singleton_append,h_step _ i v zero,
      ← (Fin.consEquiv (fun _ : Fin (c+1) => Bool)).sum_comp,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro b _
    have more : List.ofFn (Function.update v i b) =
        (pre ++ [b]) ++ List.replicate c false ++ tail := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using placed b
    have next := ih (pre := pre ++ [b]) (v := Function.update v i b) more
    rw [List.length_append,List.length_singleton] at next
    rw [next,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp [Fin.consEquiv_apply,List.ofFn_succ,pow_succ']

/-- The input and output embeddings can be arbitrary physical addresses
with the specified prefix, prepared fields and unchanged suffix. -/
theorem start_eq (start : Fin d ↪ Fin (2^q)) (f : Bits c → (Fin d ↪ Fin (2^q)))
    (pre : Fin d → List Bool) (tail : List Bool)
    (length : ∀ j, (pre j).length = b)
    (initial : ∀ j, List.ofFn ((basis q).symm (start j)) =
      pre j ++ List.replicate (header.length+c) false ++ tail)
    (final : ∀ x j, List.ofFn ((basis q).symm (f x j)) =
      pre j ++ header ++ List.ofFn x ++ tail) :
    run (init q b header c) * ProverResponseLaw.insert start =
      ∑ x : Bits c, (invSqrtTwo^c : ℂ) • ProverResponseLaw.insert (f x) := by
  ext a j : 1
  have initial' : List.ofFn ((basis q).symm (start j)) =
      pre j ++ List.replicate header.length false ++ (List.replicate c false ++ tail) := by
    simp only [initial,List.replicate_add,List.append_assoc]
  obtain ⟨u,after,place⟩ := write_column _ _ _ _ initial'
  have result := place (draw q (b+header.length) c) a
  rw [length,Equiv.apply_symm_apply] at result
  have more : List.ofFn u = (pre j ++ header) ++ List.replicate c false ++ tail := by
    simpa only [List.append_assoc] using after
  have last := draw_column u (pre j ++ header) tail c more a
  rw [List.length_append,length] at last
  have left : (run (init q b header c) * ProverResponseLaw.insert start) a j =
      run (init q b header c) a (start j) := by
    simp [Matrix.mul_apply,ProverResponseLaw.insert,mul_ite]
  rw [left,init,result,last,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro x _
  rw [← final x j]
  simp only [List.ofFn_inj,(basis q).symm.injective.eq_iff,Matrix.smul_apply,smul_eq_mul,
    ProverResponseLaw.insert]

end
end OwfCommit.SimulatorCoinsInit
