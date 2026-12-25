import V19QueryProofHistory

/-! Enumerate the upper triangle in public order and compute permutation
images and inverse images from the same rank-decoder table. -/
namespace OwfCommit.V19QueryProofEdge

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofTable (room lift source extended)
open V19RoutineProofSum (logTwo numEq testLt modulo)
open V19CircuitProofPacket (cat)
open V19RoutineProofPredicate (Checks natEq natLt iteWord transfer)
open V19RoutineProofScan (wrap project)
open V19RoutineProofTrace (record)
open V19RoutineProofSequence (Data serial)
open V19HonestProofCases (Bit)
open V19NPRowCodec (encodeNat encodeTranscript)
open HamiltonianProtocol MatrixGuess GuessCircuitCost
open V19AdaptiveVerifierProgram (History request)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open V19RankProofTable (tableOf)
open V19RoutineProofSequence (chunk)
open V19QueryProofHistory (vectorGet)

def label (right : Bool) {h : ℕ} (e : Edge h) : Word :=
  ones (if right then e.val.2.val else e.val.1.val)

def cell (right : Bool) (a b : ℕ) : Word :=
  if a < b then GraphWire.frame (ones (if right then b else a)) else []

theorem row (right : Bool) {h : ℕ} (a : Fin h) (v : List (Fin h)) :
    chunk (label right) (v.filterMap fun b =>
      if good : a < b then some (⟨(a,b),good⟩ : Edge h) else none) =
    v.flatMap (fun b => cell right a.val b.val) := by
  induction v with
  | nil => rfl
  | cons b bs ih =>
    by_cases good : a < b
    · have ok : a.val < b.val := good
      rw [List.filterMap_cons,dite_eq_left good,List.flatMap_cons]
      simp only [V19RoutineProofSequence.chunk_cons,ih]
      simp [label,cell,ok]
    · have bad : ¬ a.val < b.val := good
      rw [List.filterMap_cons,dite_eq_right good,List.flatMap_cons]
      simp [cell,bad,ih]

theorem order (right : Bool) (h : ℕ) :
    chunk (label right) (edgeOrder h) =
      (List.finRange h).flatMap (fun a =>
        (List.finRange h).flatMap (fun b => cell right a.val b.val)) := by
  rw [edgeOrder,chunk,List.flatMap_assoc]
  congr 1
  funext a
  exact row right a _

variable {X : Type} {r h : X → ℕ} {u : X → Word} {π : ∀ x, Relabeling (h x)}
    {i : ∀ x, Fin (entries (h x))} {a : ∀ x, Fin (h x)}

theorem labels (right : Bool) (input : Fits r u) (H : Computes r u (digits h)) :
    Computes r u (fun x => chunk (label right) (edgeOrder (h x))) := by
  have h₁ := room input H
  have I := V19CircuitProofTable.index input H
  have K := lift input H H
  have h₂ := room h₁ K
  have A := lift h₁ K I
  have B := V19CircuitProofTable.index h₁ K
  have L := natLt h₂ A B
  have O : Computes (source (fun i : Range h => h i.1) (source h r))
      (extended (fun i : Range h => h i.1) (extended h u)) (digits fun j : Range (fun i : Range h => h i.1) =>
      if right then j.2.val else j.1.2.val) := by
    cases right
    · exact A
    · exact B
  have M := iteWord h₂ L (wrap h₂ O) (literal h₂ [])
  have R := table (f := fun (i : Range h) (j : Fin (h i.1)) => cell right i.2.val j.val) h₁ K M
  have D := table (f := fun (x : X) (i : Fin (h x)) => (List.finRange (h x)).flatMap
    (fun j : Fin (h x) => cell right i.val j.val)) input H R
  exact D.output (fun _ => (order right _).symm)

theorem endpoints (input : Fits r u) (H : Computes r u (digits h))
    (I : Computes r u (digits fun x => (i x).val)) :
    Computes r u (digits fun x => ((edgeOrder (h x)).get (i x)).val.1.val) ∧
    Computes r u (digits fun x => ((edgeOrder (h x)).get (i x)).val.2.val) :=
  ⟨(V19RoutineProofScan.field input (labels false input H) I).output
      (fun x => V19RoutineProofSequence.nth (label false) _ (i x)),
    (V19RoutineProofScan.field input (labels true input H) I).output
      (fun x => V19RoutineProofSequence.nth (label true) _ (i x))⟩

abbrev Permutation {X : Type} (r : X → ℕ) (u : X → Word) {h : X → ℕ}
    (π : ∀ x, Relabeling (h x)) :=
  Data r u (fun _ => ones) (fun x => tableOf (π x))

theorem image (input : Fits r u) (T : Permutation r u π)
    (A : Computes r u (digits fun x => (a x).val)) :
    Computes r u (digits fun x => (π x (a x)).val) :=
  vectorGet (e := fun _ => ones) (v := fun x i => (π x i).val) (j := a) input T A

theorem inverse_sum {h : ℕ} (π : Relabeling h) (a : Fin h) :
    (∑ i : Fin h, if (π i).val = a.val then i.val else 0) = (π.symm a).val := by
  have eq (i : Fin h) : (π i).val = a.val ↔ i = π.symm a :=
    Fin.ext_iff.symm.trans π.eq_symm_apply.symm
  simp only [eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem preimage (input : Fits r u) (H : Computes r u (digits h)) (T : Permutation r u π)
    (A : Computes r u (digits fun x => (a x).val)) :
    Computes r u (digits fun x => ((π x).symm (a x)).val) := by
  let p := fun j : Range h => j.1
  have D := room input H
  have K := V19CircuitProofTable.index input H
  have B := image (a := fun j : Range h => j.2) (π := fun j => π (p j)) D
    ((V19RoutineProofPair.tail D).seq (T.restrict p)) K
  have E := natEq D B (lift input H A)
  have S := V19RoutineProofSum.sum (f := fun x i =>
    if (π x i).val = (a x).val then i.val else 0) input H
      ((iteWord D E K (number D 0)).output (by intros; dsimp only [digits,p]; split <;> rfl))
  exact numEq S (fun _ => inverse_sum ..)

end OwfCommit.V19QueryProofEdge
