import OwfCommit.Circuits.Turing.MathlibTMStep

/-!
# The quadratic simulation bound

At most `fuel` stack instructions mean at most `fuel` additional tape
cells. The machine's finite control never reads this bound. At the end
the head sits just past the last stack delimiter, at the first output
cell or a blank for an empty output.
-/
namespace OwfCommit.UniformTuringMachine.Back

open UniformWordMachine (Program Config Result)
open CircuitTMReverse (Word)
open Turing

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 2500

theorem blanks (n : ℕ) :
    ListBlank.mk (List.replicate n none : Row) = ListBlank.mk [] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,← ListBlank.cons_mk,ih,ListBlank.cons_mk,single_blank]

theorem padded (l : Row) (n : ℕ) :
    ListBlank.mk (l ++ List.replicate n none) = ListBlank.mk l := by
  induction l with
  | nil => exact blanks n
  | cons a l ih =>
    rw [List.cons_append,← ListBlank.cons_mk,ih,ListBlank.cons_mk]

theorem empty_stacks (k : ℕ) :
    store (List.replicate k []) = List.replicate k none := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,store,ih,List.replicate_succ]; rfl

theorem add_output (out : Word) (e : Option Bool) (r : Result) :
    (out ++ e.toList) ++ r.output = out ++ (Result.prepend e r).output := by
  cases e <;> simp [Result.prepend]

variable (P : Program)

theorem initial_image (w : Word) :
    image (P.start w) [] = bits w ++ List.replicate (P.extraStacks+1) none := by
  have bank : (P.start w).cells.toList = w :: List.replicate P.extraStacks [] := by
    simp [Program.start,Vector.toList_ofFn,List.ofFn_succ,List.ofFn_const]
  rw [image,bank,store,empty_stacks,bits_nil,List.append_nil,List.replicate_succ]

theorem initial (w : Word) :
    atHead (PC.main (P := P) 0) [] (image (P.start w) []) = TM0.init (w.map some) := by
  rw [atHead,Tape.mk₂,initial_image,padded]
  rfl

def budget (length fuel : ℕ) := fuel * (5*(length+fuel)+6)

theorem evaluation (fuel : ℕ) (c : Config P) (out : Word) {r : Result}
    (h : P.eval fuel c = some r) :
    ∃ L k, k ≤ budget (image c out).length fuel ∧
      Trace (machine P) (.main c.label) [] (image c out) (.seek 0 (last P) .finish)
        L (bits (out ++ r.output)) k := by
  induction fuel generalizing c out r with
  | zero => contradiction
  | succ fuel ih =>
    rw [Program.eval] at h
    split at h
    · rename_i stopped
      cases h
      simp only [List.append_nil]
      refine ⟨_,_,?_,halt P c out stopped⟩
      unfold budget image
      rw [Nat.succ_mul,List.length_append]
      omega
    · rename_i next e step
      obtain ⟨a,done,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨space,t,bt,go⟩ := single P c next e out step
      obtain ⟨L,k,bk,post⟩ := ih next (out ++ e.toList) done
      rw [add_output] at post
      refine ⟨L,t+k,?_,go.trans post⟩
      have le : k ≤ fuel * (5*((image c out).length + (fuel+1))+6) :=
        bk.trans (Nat.mul_le_mul_left _ (by omega))
      rw [budget,Nat.succ_mul]
      omega

def clock (length fuel : ℕ) := budget (length + (P.extraStacks+1)) fuel

/-- The witness is a terminal configuration of the Mathlib machine
itself. There is no decoding of its output after termination. -/
theorem run {fuel : ℕ} {w : Word} {r : Result} (h : P.run fuel w = some r) :
    Runs (machine P) w r.output (clock P w.length fuel) := by
  obtain ⟨L,k,bound,path⟩ := evaluation P fuel (P.start w) [] h
  rw [initial_image,List.length_append,bits_length,List.length_replicate] at bound
  unfold Trace at path
  rw [show (P.start w).label = 0 from rfl,initial,List.nil_append] at path
  let z := atHead (PC.seek (P := P) 0 (last P) .finish) L (bits r.output)
  exact ⟨z,⟨⟨⟨k,path⟩,bound⟩⟩,rfl,Tape.mk'_right₀ _ _⟩

end OwfCommit.UniformTuringMachine.Back
