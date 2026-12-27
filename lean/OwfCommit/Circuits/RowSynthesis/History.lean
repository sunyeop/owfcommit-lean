import OwfCommit.Circuits.RowSynthesis.Ports

/-! A single chronological word of physical steps for all probes.
Earlier test bits remain coherent and no cleanup is inserted between
two queries. -/
namespace OwfCommit.RowSynthesisHistory

open Matrix SimulatorCost VerifierInputWalk RowSynthesisBank RowSynthesisHadamard
open RowSynthesisPorts RowSynthesisProbe RowSynthesisRepeat
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000

variable {A : Type} [Fintype A] [DecidableEq A] {p n : ℕ}

def sequence (f : Fin n → Steps p) := (List.ofFn f).flatten

def localize (e : Bits n → Matrix (Space p) A ℂ) (i : Fin n) (h : Bits n) :=
  ports (fun b => e (Function.update h i b))

def Tests (W : Matrix A A ℂ) (e : Bits n → Matrix (Space p) A ℂ)
    (f : Fin n → Steps p) :=
  ∀ i h, Moves (f i) (localize e i h) (localize e i h) (query W)

variable (W : Matrix A A ℂ)

theorem first_step {e : Bits (n+1) → Matrix (Space p) A ℂ} {f : Fin (n+1) → Steps p}
    (t : Tests W e f) :
    run (f 0) * e (zero (n+1)) =
      ∑ b, e (Fin.cons b (zero n)) * test W b := by
  let g := fun b => e (Fin.cons b (zero n))
  have eq : localize e 0 (zero (n+1)) = ports g := by
    apply congrArg ports
    funext b
    apply congrArg e
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp [RowSynthesisRepeat.zero]
  have a := (t 0 (zero (n+1))).act (blank A false)
  rw [eq,extract,query_blank,concatenate] at a
  change run (f 0) * e (Fin.cons false (zero n)) = _ at a
  rw [show (Fin.cons false (zero n) : Bits (n+1)) = zero (n+1)
    from Fin.cons_self_tail (zero (n+1))] at a
  exact a

theorem later_steps {e : Bits (n+1) → Matrix (Space p) A ℂ} {f : Fin (n+1) → Steps p}
    (t : Tests W e f) (b : Bool) :
    Tests W (fun h => e (Fin.cons b h)) (Fin.tail f) := by
  intro i h
  have eq : localize (fun h => e (Fin.cons b h)) i h =
      localize e i.succ (Fin.cons b h) := by
    apply congrArg ports
    funext x
    apply congrArg e
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [Function.update_of_ne (Ne.symm i.succ_ne_zero)]
    · by_cases a : k = i <;> simp [a]
  rw [eq]
  exact t i.succ (Fin.cons b h)

theorem ordered {e : Bits n → Matrix (Space p) A ℂ} {f : Fin n → Steps p}
    (t : Tests W e f) :
    run (sequence f) * e (zero n) = ∑ h, e h * path W n h := by
  induction n with
  | zero =>
    rw [Finset.sum_eq_single_of_mem (zero 0) (Finset.mem_univ _)]
    · simp [sequence,run,path]
    · intro h _ ne
      exact (ne (Subsingleton.elim _ _)).elim
  | succ n ih =>
    have seq : sequence f = f 0 ++ sequence (Fin.tail f) := by
      rw [sequence,List.ofFn_succ,List.flatten_cons]; rfl
    rw [seq,run_append,Matrix.mul_assoc,first_step W t,Matrix.mul_sum]
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro b _
    rw [← Matrix.mul_assoc,ih (later_steps W t b),Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro h _
    simp [Fin.consEquiv,path,Matrix.mul_assoc]

theorem move {e : Bits n → Matrix (Space p) A ℂ} {f : Fin n → Steps p}
    (t : Tests W e f) :
    Moves (sequence f) (e (zero n)) (ports e) (bank (path W n)) := by
  rw [Moves,concatenate,ordered W t]

end
end OwfCommit.RowSynthesisHistory
