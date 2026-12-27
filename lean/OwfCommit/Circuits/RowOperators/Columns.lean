import OwfCommit.Circuits.RowOperators.Mark

/-! A single exchange implements the sum of the blank reflections over
all query rows. Its action is needed only with the borrowed bit clean. -/
namespace OwfCommit.RowOperatorColumns

open Matrix ClassicalInteraction SimulatorCost
open FiniteGateSet (basis)
open OpeningNativeControl (encoding)
open RowOperatorSpec (frame blank frame_injective memory memory_surjective)
open RowOperatorExchange (exchange entry empty frame_empty)
open RowOperatorMark (encoding_inj)
open ProverResponseLaw (insert)
open private OwfCommit.NativeResponseSectors.multiply_insert from OwfCommit.Extraction.NativeResponseSectors
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

variable {p k w d : ℕ} (dim : d = 2^p)

def rail (k : ℕ) (h : Bits w) (b : Bool) : Fin d ↪ Fin (2^(p+k+w+2)) :=
  (blank dim k h).trans (encoding b)

def difference (k : ℕ) (h : Bits w) :=
  insert (rail dim k h false) - insert (rail dim k h true)

def reflect (k w : ℕ) : Operator (2^(p+k+w+2)) :=
  1 - ∑ h : Bits w, difference dim k h * (difference dim k h)ᴴ

theorem all_frames (x : Bits (p+k+w)) :
    ∃ (a : Fin d) (s : Bits k) (h : Bits w), x = frame dim a s h := by
  let y : Bits (p+k) := fun i => x (Fin.castAdd w i)
  obtain ⟨a,e⟩ := memory_surjective dim (fun i => y (Fin.castAdd k i))
  refine ⟨a,fun i => y (Fin.natAdd p i),fun i => x (Fin.natAdd (p+k) i),?_⟩
  rw [frame,e]
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    refine Fin.addCases (fun t => ?_) (fun t => ?_) j
    · rw [Fin.append_left]
    · rw [Fin.append_right]
  · rw [Fin.append_right]

theorem test (a j : Fin d) (s : Bits k) (h g : Bits w) (b c : Bool) :
    encoding b (basis _ (frame dim a s h)) = rail dim k g c j ↔
      a = j ∧ s = (fun _ => false) ∧ h = g ∧ b = c := by
  constructor
  · intro eq
    obtain ⟨x,y⟩ := encoding_inj eq
    obtain ⟨u,v,t⟩ := frame_injective dim ((basis _).injective x)
    exact ⟨u,v,t,y⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    rfl

theorem summand (a : Fin d) (s : Bits k) (h g : Bits w) (b : Bool)
    (i : Fin (2^(p+k+w+2))) :
    (difference dim k g * (difference dim k g)ᴴ) i (encoding b (basis _ (frame dim a s h))) =
      if s = (fun _ => false) ∧ h = g then
        insert (rail dim k g b) i a - insert (rail dim k g (!b)) i a else 0 := by
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · by_cases e : s = fun _ => false
    · by_cases r : h = g
      · cases b <;> simp [difference,Matrix.conjTranspose_apply,ProverResponseLaw.insert,test,-OpeningNativeControl.encoding_at,e,r]
      · simp [difference,Matrix.conjTranspose_apply,ProverResponseLaw.insert,test,-OpeningNativeControl.encoding_at,e,r]
    · simp [difference,Matrix.conjTranspose_apply,ProverResponseLaw.insert,test,-OpeningNativeControl.encoding_at,e]
  · intro j _ ne
    simp [difference,Matrix.conjTranspose_apply,ProverResponseLaw.insert,test,-OpeningNativeControl.encoding_at,Ne.symm ne]

theorem exchange_on (k w : ℕ) (b : Bool) :
    run (exchange p k w) * insert (encoding b) = reflect dim k w * insert (encoding b) := by
  ext i j : 1
  obtain ⟨x,rfl⟩ := (basis (p+k+w)).surjective j
  obtain ⟨a,s,h,rfl⟩ := all_frames (k := k) (w := w) dim x
  rw [OwfCommit.NativeResponseSectors.multiply_insert,OwfCommit.NativeResponseSectors.multiply_insert,
    entry,reflect,Matrix.sub_apply,Matrix.one_apply,Matrix.sum_apply]
  simp_rw [summand]
  by_cases e : s = fun _ => false
  · have hit := (frame_empty dim a s h).mpr e
    rw [hit]
    subst s
    simp only [true_and,Finset.sum_ite_eq,Finset.mem_univ,ite_true,Bool.xor_true]
    change insert (rail dim k h (!b)) i a = insert (rail dim k h b) i a - _
    abel
  · have miss := Bool.eq_false_iff.mpr (mt (frame_empty dim a s h).mp e)
    simp [e,miss]

end
end OwfCommit.RowOperatorColumns
