import OwfCommit.Hashing.IndexedWireHash

/-! Every unary width is bounded by the initial register and measured steps. -/
namespace OwfCommit.HonestImplementationWidth

open FairTapeMachine IndexedWireHash PublicHashKey
open HonestArgumentCost (Polynomial)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

theorem counter_eval (P : CounterProgram) {fuel cap : ℕ} {pc : Fin (P.labels+1)}
    {v : Fin (P.registers+1) → ℕ} {out k : ℕ} (bound : ∀ i, v i ≤ cap)
    (h : P.eval fuel pc v = some (out,k)) : out ≤ cap+k := by
  induction fuel generalizing cap pc v k with
  | zero => simp [CounterProgram.eval] at h
  | succ fuel ih =>
    simp only [CounterProgram.eval] at h
    have step (j r) (le : ∀ i, r i ≤ cap+1) (next : (P.eval fuel j r).map
        (fun (result, spent) => (result,spent+1)) = some (out,k)) : out ≤ cap+k := by
      obtain ⟨⟨a,b⟩,go,e⟩ := Option.map_eq_some_iff.mp next
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      have := ih le go
      omega
    split at h
    · rename_i i eq
      cases h
      have := bound i
      omega
    · refine step _ _ ?_ h
      intro i
      simp only [Function.update_apply]
      split
      · exact Nat.succ_le_succ (bound _)
      · exact Nat.le_succ_of_le (bound _)
    · split at h
      · exact step _ _ (fun i => Nat.le_succ_of_le (bound i)) h
      · refine step _ _ ?_ h
        intro i
        simp only [Function.update_apply]
        split
        · exact (Nat.sub_le ..).trans (Nat.le_succ_of_le (bound _))
        · exact Nat.le_succ_of_le (bound _)

theorem log_output (x : ℕ) : (WidthProgram.log x).1 ≤ (WidthProgram.log x).2 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rw [WidthProgram.log]
    split
    · have := ih ((x+1)/2) (by omega)
      dsimp only
      omega
    · exact Nat.zero_le _

theorem ceil_output (x y : ℕ) :
    (WidthProgram.ceiling x y).1 ≤ (WidthProgram.ceiling x y).2 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rw [WidthProgram.ceiling]
    split
    · have := ih (x-y) (by omega)
      dsimp only
      omega
    · exact Nat.zero_le _

theorem pow7_output (x : ℕ) :
    (WidthProgram.septenaryPower x).1 ≤ (WidthProgram.septenaryPower x).2 := by
  cases x <;> simp only [WidthProgram.septenaryPower] <;> omega

theorem output_le (W : WidthProgram) (n : ℕ) : (W.execute n).1 ≤ n+(W.execute n).2 := by
  induction W with
  | counter P c k =>
    simp only [WidthProgram.execute]
    cases h : P.run (c*(n+1)^k) n with
    | none => exact Nat.zero_le _
    | some ans =>
      obtain ⟨x,y⟩ := ans
      apply counter_eval P (pc := 0) (v := fun i => if i = 0 then n else 0) _ h
      intro i
      split <;> omega
  | input | literal | add | sub => simp only [WidthProgram.execute]; omega
  | max => simp only [WidthProgram.execute]; apply Nat.max_le.mpr; constructor <;> omega
  | mul x y _ _ =>
    simp only [WidthProgram.execute, Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega
  | ceilDiv x y _ _ =>
    have := ceil_output (x.execute n).1 (y.execute n).1
    simp only [WidthProgram.execute]
    omega
  | log2 x _ =>
    have := log_output (x.execute n).1
    simp only [WidthProgram.execute]
    omega
  | pow7 x _ =>
    have := pow7_output (x.execute n).1
    simp only [WidthProgram.execute]
    omega
  | ifLt x y yes no _ _ hy hn =>
    simp only [WidthProgram.execute]
    split <;> omega

theorem polynomial {w : ℕ → ℕ} (C : WidthCode w) : Polynomial w := by
  obtain ⟨a,k,h⟩ := C.polynomial
  refine ⟨a+1,k+1,fun n => ?_⟩
  have en := output_le C.program n
  rw [C.result] at en
  have first : (C.program.execute n).2 ≤ a*(n+1)^k := h n
  have next : n+1 ≤ (n+1)^(k+1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ n+1) (by omega : 1 ≤ k+1)
  have le := Nat.mul_le_mul_left a (Nat.pow_le_pow_right (by omega : 1 ≤ n+1) (Nat.le_succ k))
  change a*(n+1)^k ≤ a*(n+1)^(k+1) at le
  rw [Nat.add_mul,Nat.one_mul]
  omega

theorem hash_sizes {F : NativeTargetHash.Family} {I : Index F} (C : Code I) :
    Polynomial I.length ∧ Polynomial F.input ∧ Polynomial F.output ∧
    Polynomial (compositeBudget C) :=
  ⟨polynomial C.indexWidth,polynomial C.inputWidth,polynomial C.outputWidth,
    compositeBudget_polynomial C (polynomial C.indexWidth) (polynomial C.inputWidth)⟩

end OwfCommit.HonestImplementationWidth
