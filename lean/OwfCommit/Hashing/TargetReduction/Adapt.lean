import OwfCommit.Hashing.TargetReduction.Bound
import OwfCommit.Hashing.TargetReduction.Condition

/-! Preserve the reduction when serializing and padding the key, or copying a suffix of the input unchanged. -/
namespace OwfCommit.TargetReductionAdapt

open TargetReductionMean TargetReductionBound TargetReductionCondition
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {K X Y I J U V S A : Type} {v : ℕ}

def replace (e : J ≃ K × S) (j : J) (k : K) := e.symm (k,(e j).2)

theorem resample_equiv [Fintype J] [Fintype K] [Fintype S] [Nonempty K]
    (e : J ≃ K × S) (f : J → ℝ) :
    avg f = avg (fun j => avg (fun k => f (replace e j k))) := by
  let g := fun y : K × S => f (e.symm y)
  rw [← avg_equiv e.symm f]
  conv_rhs => rw [← avg_equiv e.symm]
  rw [avg_pair]
  conv_rhs => rw [avg_pair]
  simp only [replace,Equiv.apply_symm_apply,avg_const]
  rw [avg_comm]

variable (t : Trial v K X Y I) (keys : J ≃ K × S)
    (input : U ≃ X × A) (output : Y × A ≃ V)

def widen : Trial v J U V I where
  eval j u := output (t.eval (keys j).1 (input u).1,(input u).2)
  edit i y j u := replace keys j (t.edit i y (keys j).1 (input u).1)
  read i j z := t.read i (keys j).1 (input z).1

theorem project {j : J} {x z : U} (h : (widen t keys input output).collides j x z) :
    t.collides (keys j).1 (input x).1 (input z).1 := by
  obtain ⟨ne,same⟩ := h
  obtain ⟨a,b⟩ := Prod.mk.inj (output.injective same)
  exact ⟨fun eq => ne (input.injective (Prod.ext eq b.symm)),a⟩

variable [Fintype J] [Fintype K] [Fintype S] [Nonempty K] [Nonempty J] [Fintype I]

theorem secure {g : Bits v → Bits v} {e : ℝ} (h : t.Bound g e) :
    (widen t keys input output).Bound g e := by
  intro C _ p z x
  have repeatKey (j k l) : replace keys (replace keys j k) l = replace keys j l := by
    simp [replace]
  have readKey (j k) : (keys (replace keys j k)).1 = k := by simp [replace]
  have b := t.lift g h p (fun j c => (input (z j c)).1) (fun _ => (input x).1)
    (replace keys) (resample_equiv keys) (fun _ _ => rfl) repeatKey (fun j => (keys j).1) readKey
  apply le_trans _ b
  exact avg_mono fun j => p.mono j fun _ => project t keys input output

end
end OwfCommit.TargetReductionAdapt
