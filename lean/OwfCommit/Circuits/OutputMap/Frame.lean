import OwfCommit.Circuits.Wiring.Basic
import OwfCommit.Simulation.Coherent.Compute
import OwfCommit.OneWayness.Normalization.Basis

/-! Place the output register of a reversible classical computation before its
input. The flag and the payload now have fixed physical origins 0 and 1. -/
namespace OwfCommit.SamplerOutputFrame

open FiniteGateSet SimulatorCost UniformInverter
open CircuitWiring (rename run_rename)
open UniformWordMachine (Machine)
open ReversibleOWF (capacity compileAtWidth registers qubits)
open StackProgramCompose (Outputs)
open NormalizationBasis (layout)
open scoped Classical
noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

abbrev size (m w o : ℕ) := m+w+o+1
def work (M : Machine) (m : ℕ) :=
  (M.fuel m+1) * ReversibleTransducerStep.width M.program (capacity M m)

def rotate (m w o : ℕ) : Fin (size m w o) ↪ Fin (size m w o) where
  toFun i := ⟨if i.val < m+w then o+1+i.val else i.val-(m+w), by
    have hi := i.isLt
    unfold size at *
    split <;> omega⟩
  inj' := by
    intro i j eq
    have h := congrArg Fin.val eq
    simp only at h
    apply Fin.ext
    unfold size at *
    split at h <;> split at h <;> omega

def source (h q w o : ℕ) : Fin q ↪ Fin (size (h+q) w o) where
  toFun i := ⟨o+1+(h+i.val),by unfold size; omega⟩
  inj' := by intro i j eq; exact Fin.ext (by simpa using congrArg Fin.val eq)

variable {m w o q h : ℕ}

def frame (w : ℕ) (x : Bits m) (z : Bits o) : Bits (size m w o) := fun i =>
  if k : i.val < o then z ⟨_,k⟩
  else if k : o+1 ≤ i.val ∧ i.val < o+1+m then x ⟨i.val-(o+1),by omega⟩
  else false

theorem back (M : Machine) (x : Bits m) (z : Bits o) :
    frame (work M m) x z ∘ rotate m (work M m) o = registers M m o x z := by
  funext i
  let w := work M m
  change frame w x z ⟨if i.val < m+w then o+1+i.val else i.val-(m+w),_⟩ =
    if k : i.val < m then x ⟨_,k⟩ else
    if k : i.val < m+w+o ∧ m+w ≤ i.val then z ⟨i.val-(m+w),by omega⟩ else false
  unfold frame
  by_cases hi : i.val < m+w
  · simp only [ite_eq_left hi]
    rw [dite_eq_right (by omega)]
    by_cases h : i.val < m
    · rw [dite_eq_left (by omega),dite_eq_left h]
      exact congrArg x (Fin.ext (by simp))
    · rw [dite_eq_right (by omega),dite_eq_right h,dite_eq_right (by omega)]
  · simp only [ite_eq_right hi]
    rw [dite_eq_right (by omega : ¬ i.val < m)]
    by_cases h : i.val < m+w+o
    · rw [dite_eq_left (by omega),dite_eq_left (by omega)]
    · have htop : i.val < m+w+o+1 := i.isLt
      rw [dite_eq_right (by omega),dite_eq_right (by omega),dite_eq_right (by omega)]

def processor (M : Machine) (m o : ℕ) :=
  rename (rotate m (work M m) o) (compileAtWidth M m o)

theorem action (M : Machine) (x : Bits m) (z : Bits o)
    (ok : Outputs M m (inputWord m x) (List.ofFn z)) (a : Bits (size m (work M m) o)) :
    run (processor M m o) (basis _ a) (basis _ (frame (work M m) x (fun _ : Fin o => false))) =
      if a = frame (work M m) x z then 1 else 0 := by
  let e := rotate m (work M m) o
  have onto : Function.Surjective e := Finite.surjective_of_injective e.injective
  have all (i) : i ∈ Set.range e := onto i
  have same : (a ∘ e = registers M m o x z) ↔ a = frame (work M m) x z := by
    rw [← back]
    exact ⟨fun h => funext fun i => by obtain ⟨j,rfl⟩ := onto i; exact congrFun h j,
      fun h => by rw [h]⟩
  rw [processor,run_rename,ite_eq_left (fun i h => (h (all i)).elim),back]
  refine (CoherentSimulationCompute.decoded M x z ok (fun _ => false) (a ∘ e)).trans ?_
  have out : (fun j => Bool.xor false (z j)) = z := by funext j; simp
  rw [out]
  exact if_congr same rfl rfl

theorem inside (head : Bits h) (z : Bits o) (y : Bits q) :
    frame w (Fin.append head y) z ∘ source h q w o = y := by
  funext i
  simp only [Function.comp_apply,source,Function.Embedding.coeFn_mk,frame]
  rw [dite_eq_right (by omega),dite_eq_left (by omega)]
  exact (congrArg (Fin.append head y) (show _ = Fin.natAdd h i from Fin.ext (by simp))).trans
    (Fin.append_right head y i)

theorem outside (head : Bits h) (z : Bits o) (x y : Bits q) (i : Fin (size (h+q) w o))
    (ne : i ∉ Set.range (source h q w o)) :
    frame w (Fin.append head x) z i = frame w (Fin.append head y) z i := by
  unfold frame
  split
  · rfl
  split
  · have lt : i.val - (o+1) < h := by
      by_contra! hn
      exact ne ⟨⟨i.val-(o+1)-h,by omega⟩,Fin.ext (by simp only [source,Function.Embedding.coeFn_mk]; omega)⟩
    let j : Fin h := ⟨_,lt⟩
    exact (Fin.append_left head x j).trans (Fin.append_left head y j).symm
  · rfl

theorem fitted : layout.Fits o (size m w (o+1)) := by
  simp only [layout,Readout.Fits,size]
  omega

theorem read (x : Bits m) (z : Bits o) (b : Bool) :
    layout.read o (size m w (o+1)) (basis _ (frame w x (Fin.cons b z))) =
      if b then some z else none := by
  rw [Readout.read_basis _ fitted]
  have start : frame w x (Fin.cons b z) 0 = b := by simp [frame]
  change (if frame w x (Fin.cons b z) 0 then
    some (fun i : Fin o => frame w x (Fin.cons b z) ⟨1+i.val,by unfold size; omega⟩)
    else none) = _
  have tail : (fun i : Fin o => frame w x (Fin.cons b z) ⟨1+i.val,by unfold size; omega⟩) = z := by
    funext i
    unfold frame
    rw [dite_eq_left (show 1+i.val < o+1 by omega)]
    exact (congrArg (Fin.cons b z) (show _ = i.succ from Fin.ext (Nat.add_comm _ _))).trans
      (Fin.cons_succ ..)
  rw [start,tail]

end
end OwfCommit.SamplerOutputFrame
