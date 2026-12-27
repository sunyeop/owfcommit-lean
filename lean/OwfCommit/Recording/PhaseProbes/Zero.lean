import OwfCommit.Recording.PhaseProbes.Enable

/-! Exact reflection about a clean bitfield, including an empty bitfield. -/
namespace OwfCommit.PhaseProbeZero
open StackProgramCode WordAlgorithmGrowth WordAlgorithmCalc
open PhaseProbeUniform PhaseProbeEnable
open RowSynthesisMoments RowSynthesisHadamard RowSynthesisRepeat RowSynthesisProbe
open Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

def sign {n : ℕ} (h : Bits n) := decide (h ≠ zero n)

theorem uniform : ∃ S : SignMachine, ∀ n (h : Bits n), S.Reads (List.ofFn h) (sign h) := by
  let u := fun x : Σ n, Bits n => List.ofFn x.2
  have fit : Fits (span u) u := self _
  have H := identity (span u) u
  have N := HonestImplementationBits.width (n := Sigma.fst) (y := fun x => x.2) fit H
  have Z : Computes (span u) u (fun x => List.ofFn (zero x.1)) :=
    (WordAlgorithmBit.uniformBits fit N false).output fun _ => (List.ofFn_const _ false).symm
  have test : Computes (span u) u (fun x => [sign x.2]) := by
    apply (HonestImplementationBits.neg fit (WordAlgorithmEqual.words fit H Z)).output
    intro x
    simp [sign,u,List.ofFn_injective.eq_iff]
  obtain ⟨S,h⟩ := PhaseProbeUniform.machine u (fun x => sign x.2) test
  exact ⟨S,fun n x => h ⟨n,x⟩⟩

variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}

theorem clean_entry (x y : A × Bits n) :
    (blank A (zero n) * (blank A (zero n))ᴴ) x y =
      if x = y ∧ x.2 = zero n then 1 else 0 := by
  rcases x with ⟨a,h⟩
  rcases y with ⟨b,g⟩
  by_cases hh : h = zero n <;> by_cases gg : g = zero n
  · subst h g
    simp [Matrix.mul_apply,blank,RowSynthesisBank.bank,Matrix.one_apply]
  · simp [Matrix.mul_apply,blank,RowSynthesisBank.bank,hh,gg,Ne.symm gg]
  · simp [Matrix.mul_apply,blank,RowSynthesisBank.bank,hh]
  · simp [Matrix.mul_apply,blank,RowSynthesisBank.bank,hh]

theorem entry (x y : A × Bits n) :
    reflect (blank A (zero n)) x y = if x = y then (phase (sign x.2) : ℂ) else 0 := by
  rw [reflect,Matrix.sub_apply,Matrix.add_apply,clean_entry,Matrix.one_apply]
  by_cases e : x = y
  · subst y
    by_cases h : x.2 = zero n <;> norm_num [sign,phase,h]
  · simp [e]

theorem realize (S : SignMachine) (H : ∀ n (h : Bits n), S.Reads (List.ofFn h) (sign h))
    (n s : ℕ) (label : A ↪ Fin (2^s)) :
    Diagonal S n s (fun x : A × Bits n => List.ofFn x.2) (fun x => label x.1)
      (reflect (blank A (zero n))) := by
  refine ⟨fun _ => List.length_ofFn,?_,fun x => sign x.2,fun _ => H n _,entry⟩
  intro x y h e
  exact Prod.ext (label.injective e) (List.ofFn_injective h)

end
end OwfCommit.PhaseProbeZero
