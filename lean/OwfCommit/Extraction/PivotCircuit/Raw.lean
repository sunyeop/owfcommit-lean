import OwfCommit.Extraction.PivotCircuit.Init
import OwfCommit.Circuits.Arithmetic.Logic

/-! Exact raw stream of the fixed header, public row copy and live tag. -/
namespace OwfCommit.PivotCircuitRaw

open StackProgramCode (Word)
open UniformWordMachine (Machine)
open CoherentSimulationShape (Setup workspace clock zeroes work outputs trace_length)
open PivotCircuitWire (width)
open PivotCircuitInit (programs pins init expressions constant copy initTrace expressions_eval)
open FiniteGateSet (RawStep)
open GateStream (rawStep)
open GateArithmeticLogic (column direct layer exact_layer)
open ReversibleTransducerLogic (Test)
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def front (B : Setup) := false :: (B.header ++ clock B 0)
def stop (B : Setup) (M : Machine) := B.t * B.k + work B M + outputs B + 2

def writes (src dst n c : ℕ) (hdr : Word) (j : ℕ) : List RawStep :=
  if e : j < hdr.length then
    if hdr[j] then [⟨.x (dst+j),false⟩] else []
  else if j < hdr.length + c then
    [⟨.cnot (src+(j-hdr.length)) (dst+j),false⟩]
  else if j < n then [] else [⟨.x (dst+j),false⟩]

private theorem split (B : Setup) (M : Machine) :
    expressions B M =
      (front B).map (constant B.c) ++ (List.ofFn (@copy B.c) ++
        (List.replicate (stop B M) [] ++ [constant B.c true])) := by
  have e : zeroes (B.t*B.k) ++ zeroes (work B M) ++ zeroes (outputs B) ++
      [false,false,true] = zeroes (stop B M) ++ [true] := by
    rw [stop,CoherentSimulationShape.zeroes_add _ 2,
      CoherentSimulationShape.zeroes_add _ (outputs B),
      CoherentSimulationShape.zeroes_add _ (work B M)]
    simp only [List.append_assoc]
    rfl
  rw [expressions,e,List.map_append,List.append_assoc]
  simp only [front,zeroes,List.map_replicate]
  rfl

theorem length (B : Setup) (M : Machine) :
    workspace B M = (front B).length + B.c + stop B M := by
  have h := congrArg List.length (expressions_eval B M (fun _ => false))
  have sz : (initTrace B M (fun _ => false)).length = workspace B M :=
    trace_length B M false (Nat.zero_le _) _ (Nat.zero_le _) _
  rw [split, List.length_append, sz] at h
  simp only [List.length_map,List.length_append,List.length_ofFn,List.length_replicate,
    List.length_singleton] at h
  omega

theorem selection (B : Setup) (M : Machine) (j : Fin (workspace B M + 1)) :
    programs B M j =
      if e : j.val < (front B).length then constant B.c (front B)[j.val]
      else if e : j.val < (front B).length + B.c then
        copy (w := B.c) ⟨j.val-(front B).length,by omega⟩
      else if j.val < workspace B M then [] else constant B.c true := by
  rw [programs,split]
  have len := length B M
  by_cases h : j.val < (front B).length
  · rw [dite_eq_left h,List.getElem?_append_left (by simpa using h)]
    simp [h]
  rw [dite_eq_right h,List.getElem?_append_right (by simpa using Nat.le_of_not_lt h),List.length_map]
  by_cases k : j.val < (front B).length + B.c
  · rw [dite_eq_left k,List.getElem?_append_left (by simp; omega)]
    rw [List.getElem?_eq_getElem (by simp; omega),List.getElem_ofFn]
    rfl
  rw [dite_eq_right k,List.getElem?_append_right (by simp; omega),List.length_ofFn]
  by_cases u : j.val < workspace B M
  · rw [ite_eq_left u,List.getElem?_append_left (by simp; omega)]
    rw [List.getElem?_eq_getElem (by simp; omega),List.getElem_replicate]
    rfl
  · rw [ite_eq_right u,List.getElem?_append_right (by simp; omega),List.length_replicate]
    rw [show j.val - (front B).length - B.c - stop B M = 0 by omega]
    rfl

theorem arity (B : Setup) (M : Machine) (j) (t : Test B.c)
    (ht : t ∈ programs B M j) : t.literals.length ≤ 4 := by
  rw [selection] at ht
  split at ht
  · unfold constant at ht
    split at ht <;> simp at ht
    subst t
    simp
  split at ht
  · simp [copy] at ht
    subst t
    simp
  split at ht <;> simp [constant] at ht
  subst t
  simp

theorem write_column (B : Setup) (M : Machine) (src dst spare : ℕ) (j : Fin (workspace B M + 1)) :
    (column src (dst+j.val) spare (programs B M j)).map direct =
      writes src dst (workspace B M) B.c (front B) j.val := by
  rw [selection,writes]
  split
  · rename_i h
    cases e : (front B)[j.val] <;> rfl
  split
  · rfl
  split <;> rfl

theorem stream (s : ℕ) (B : Setup) (M : Machine) :
    (init s B M).map rawStep = (List.finRange (workspace B M + 1)).flatMap
      (fun j => writes (B.p+width (workspace B M) s) B.p (workspace B M) B.c (front B) j.val) := by
  rw [init,exact_layer _ (B.p+width (workspace B M) s) B.p _ (fun _ => rfl)
    (fun _ => rfl) rfl _ (arity B M),layer,List.map_flatMap]
  exact List.flatMap_congr fun j _ => write_column B M _ _ _ j

end
end OwfCommit.PivotCircuitRaw
