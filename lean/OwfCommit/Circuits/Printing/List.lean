import OwfCommit.Circuits.Printing.Sequence
import OwfCommit.Circuits.Printing.Totals
import OwfCommit.Circuits.GateLists.RoutingUniform

/-!
# Indexing the gate list in the order of execution

The gates of a block only need the sum of the widths of *later*
blocks. The unused trailing wires allocated to earlier blocks do not
affect the numerical addresses of the remaining gates.
-/
namespace OwfCommit.PrintedCircuit

open GateStream (rawStep)
open VerifierInputList (Commands)
open WordAlgorithmCalc (Fits Computes)
open WordAlgorithmJoin (digits plus number)
open WordAlgorithmList (concatenate)
open CircuitExchange (uniform shift_uniform)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxRecDepth 3000

namespace Block

variable {p n : ℕ}

def rest (f : Fin n → Block p) (i : Fin n) : ℕ :=
  (((List.finRange n).drop (i.val+1)).map (fun j => (f j).width)).sum

def part (f : Fin n → Block p) (i : Fin n) :=
  (slot p (rest f i) (f i).low (f i).array.word).map rawStep

theorem commands (f : Fin n → Block p) :
    (combine ((List.finRange n).map f)).word.map rawStep =
      (List.finRange n).flatMap (part f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ,List.map_cons,List.map_map,combine,Flat.prepend_raw,
      ih (f ∘ Fin.succ),List.flatMap_cons,List.flatMap_map]
    apply congrArg₂ List.append
    · rw [extra,part,rest,List.finRange_succ,Fin.val_zero,List.drop_succ_cons,List.drop_zero,
        List.map_map,List.map_map]
      rfl
    · apply congrArg (fun g : Fin n → _ => (List.finRange n).flatMap g)
      funext i
      simp only [Function.comp_def,part,rest,Fin.val_succ]
      rw [List.finRange_succ,List.drop_succ_cons,← List.map_drop,List.map_map]
      rfl

theorem compile_slot {X : Type} {r p l : X → ℕ} {u : X → Message}
    {C : ∀ x, Block (p x)} (F : Fits r u) (P : Computes r u (digits p))
    (L : Computes r u (digits l)) (Q : Computes r u (digits fun x => (C x).width))
    (U : Commands r u (fun x => (C x).array.word.map rawStep)) :
    Commands r u (fun x =>
      (slot (p x) (l x) (C x).low (C x).array.word).map rawStep) := by
  have K := plus F P L
  have B := plus F P (plus F L (number F 2))
  have N := plus F K Q
  have S := uniform F N (number F 0) B P (fun x => by omega)
    (fun x => by unfold width; omega)
  have A := shift_uniform (w := fun x => (C x).array.word) F N K Q U (fun _ => le_rfl)
  simp only [slot,List.map_append]
  exact concatenate F (concatenate F S A) S

end Block
end
end OwfCommit.PrintedCircuit
