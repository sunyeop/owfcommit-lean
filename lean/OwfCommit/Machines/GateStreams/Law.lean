import OwfCommit.Machines.GateStreams.Layer
import OwfCommit.Machines.GateStreams.Mask

/-! Exact operation of the synthesized array on every legal program, including the empty word and unused slots. -/
namespace OwfCommit.GateStreamCodeLaw

open SimulatorCost FiniteGateSet
open StackProgramCode (Word)
open GateStream (rawStep)
open VerifierInputWalk (Steps)
open AdaptiveInstructionLayerDictionary (instructions entry)
open AdaptiveOpcode (Count)
open AdaptiveInstructionLayer (selected selected_oneHot sector)
open GateStreamCodeMask (row mark idle tape width found tape_length)
open GateStreamCodeLayer (choices sizeOfBank bank layer size_eq)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def pick {α : Type} : List α → Word → List α
  | a::l,b::t => (if b then [a] else []) ++ pick l t
  | _,_ => []

theorem pick_fn {α : Type} {n : ℕ} (ops : Fin n → α) (p : Bits n) :
    pick (List.ofFn ops) (List.ofFn p) =
      (List.finRange n).flatMap (fun i => if p i then [ops i] else []) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,pick,List.finRange_succ,List.flatMap_cons,List.flatMap_map,ih]

theorem pick_selected {q : ℕ} (ops : Steps q) (p : Bits ops.length) :
    pick ops (List.ofFn p) = selected (fun i => [ops.get i]) p := by
  have h := pick_fn ops.get p
  rw [List.ofFn_get] at h
  exact h

theorem pick_one {q : ℕ} (s : Step gates (2^q)) :
    pick (instructions q) (mark q (rawStep s)) = [s] := by
  rw [found,pick_selected,selected_oneHot]
  exact congrArg (fun t => [t]) (AdaptiveOpcode.instruction_index s)

theorem pick_zero {α : Type} (a : List α) (n : ℕ) : pick a (List.replicate n false) = [] := by
  induction a generalizing n with
  | nil => cases n <;> rfl
  | cons g l ih => cases n <;> first | rfl | exact ih _

theorem join {α : Type} (a b : List α) (v w : Word) (eq : v.length = a.length) :
    pick (a ++ b) (v ++ w) = pick a v ++ pick b w := by
  induction a generalizing v with
  | nil =>
    have h : v = [] := List.eq_nil_of_length_eq_zero eq
    rw [h]; rfl
  | cons g a ih =>
    cases v with
    | nil => simp at eq
    | cons f v =>
      rw [List.cons_append,List.cons_append,pick,pick,ih _ (by simpa using eq),List.append_assoc]

theorem first_row (q : ℕ) (l : List RawStep) (i : ℕ) :
    row q l (i+1) = row q l.tail i := by
  cases l with
  | nil => simp [row]
  | cons g l =>
    by_cases h : i < l.length
    · rw [row,dite_eq_left (by simpa using h),row,dite_eq_left (by simpa using h)]
      rfl
    · rw [row,dite_eq_right (by simpa using h),row,dite_eq_right (by simpa using h)]

theorem tape_succ (q m : ℕ) (l : List RawStep) :
    tape q (m+1) l = row q l 0 ++ tape q m l.tail := by
  rw [tape,List.finRange_succ,List.flatMap_cons,List.flatMap_map]
  simp only [Fin.val_succ,first_row,tape,Fin.val_zero]

theorem choices_succ (q m : ℕ) : choices q (m+1) = instructions q ++ choices q m := by
  rw [choices,List.finRange_succ,List.flatMap_cons,List.flatMap_map]
  rfl

theorem picked {q : ℕ} (ops : Steps q) (m : ℕ) (fits : ops.length ≤ m) :
    pick (choices q m) (tape q m (ops.map rawStep)) = ops := by
  induction m generalizing ops with
  | zero =>
    obtain rfl : ops = [] := by simpa using fits
    rfl
  | succ m ih =>
    rw [choices_succ,tape_succ,join _ _ _ _ (width ..)]
    cases ops with
    | nil =>
      change pick (instructions q) (List.replicate (Count q) false) ++
        pick (choices q m) (tape q m (([] : Steps q).map rawStep)) = []
      rw [pick_zero,ih [] (by simp)]; rfl
    | cons s ops =>
      change pick (instructions q) (mark q (rawStep s)) ++ pick (choices q m)
        (tape q m (ops.map rawStep)) = _
      rw [pick_one,ih _ (by simpa using fits)]
      rfl

def program (q m : ℕ) (l : List RawStep) : Bits (sizeOfBank q m) :=
  fun i => (tape q m l).get ⟨i.val,by rw [tape_length,← size_eq]; exact i.isLt⟩

theorem stored (q m : ℕ) (l : List RawStep) : List.ofFn (program q m l) = tape q m l := by
  apply List.ext_getElem
  · rw [List.length_ofFn,tape_length,size_eq]
  · intro i h h'
    rw [List.getElem_ofFn]
    rfl

theorem selected_program {q : ℕ} (ops : Steps q) (m : ℕ) (fits : ops.length ≤ m) :
    selected (bank q m) (program q m (ops.map rawStep)) = ops := by
  have eq := pick_selected (choices q m) (program q m (ops.map rawStep))
  rw [stored,picked _ _ fits] at eq
  exact eq.symm

theorem execution {q : ℕ} (ops : Steps q) (m : ℕ) (fits : ops.length ≤ m) :
    let E := ProverResponseLaw.insert (sector q (program q m (ops.map rawStep)))
    run (layer q m) * E = E * run ops := by
  dsimp only
  rw [layer,AdaptiveInstructionLayer.initialized,selected_program _ _ fits]

end OwfCommit.GateStreamCodeLaw
