import V19GuardProofBasic

/-! Compute the spanning-cycle predicate using h expansions of a vertex mask. -/
namespace OwfCommit.V19GuardProofCycle

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofTable (room lift source extended)
open V19RoutineProofSum (numEq)
open V19CircuitProofPacket (cat)
open V19RoutineProofPredicate (Checks natEq natLt iteWord transfer)
open V19RoutineProofScan (skip scan wrap field prefixLen)
open V19RoutineProofTrace (record)
open V19RoutineProofSequence (Data)
open V19HonestProofCases (Bit byTest)
open V19HonestProofBits (both len neg)
open V19QueryProofBinary (count)
open V19QueryProofEdge (endpoints Permutation)
open HamiltonianProtocol MatrixGuess
open V19PublicKey V19IndexedWireHash
open V19FairTapeMachine (WidthCode)
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false

open V19GuardProofBasic
open V19RoutineProofSum (testLt)

variable {X : Type} {r h : X → ℕ} {u : X → Word} {C : ∀ x, Cycle (h x)}
    {a b : ∀ x, Fin (h x)}

theorem liftWord {v : X → Word} (input : Fits r u) (H : Computes r u (digits h))
    (V : Computes r u v) : Computes (source h r) (extended h u) (fun i => v i.1) :=
  (V19RoutineProofPair.tail (room input H)).seq (V.restrict (fun i : Range h => i.1))

def flags {k : ℕ} (C : Cycle k) := List.ofFn (fun i => decide ((edgeOrder k).get i ∈ C))

theorem adj (input : Fits r u) (H : Computes r u (digits h))
    (V : Computes r u (fun x => flags (C x)))
    (A : Computes r u (digits fun x => (a x).val)) (B : Computes r u (digits fun x => (b x).val)) :
    Checks r u (fun x => adjacent (C x) (a x) (b x)) := by
  apply byTest input (natEq input A B)
  · intro Y p eq
    apply (literal (Poly.restrict input p) [false]).output
    intro y
    have same := Fin.ext (show (a (p y)).val = (b (p y)).val from of_decide_eq_true (eq y))
    simp [adjacent,same]
  · intro Y p ne
    have distinct (y : Y) : a (p y) ≠ b (p y) :=
      fun eq => (of_decide_eq_false (ne y)) (congrArg Fin.val eq)
    let e := fun y => Edge.between (a (p y)) (b (p y)) (distinct y)
    have D := Poly.restrict input p
    have U := A.restrict p
    have W := B.restrict p
    have L : Computes (fun y => r (p y)) (fun y => u (p y)) (digits fun y => (e y).val.1.val) := by
      apply numEq (testLt D U W U W)
      intro y
      unfold e Edge.between
      split <;> simp_all only [Fin.lt_def,dite_true,dite_false]
    have R : Computes (fun y => r (p y)) (fun y => u (p y)) (digits fun y => (e y).val.2.val) := by
      apply numEq (testLt D U W W U)
      intro y
      unfold e Edge.between
      split <;> simp_all only [Fin.lt_def,dite_true,dite_false]
    apply (graphRead (G := fun y z => decide (z ∈ C (p y))) (e := e) D (H.restrict p)
      (V.restrict p) L R).output
    intro y
    simp only [adjacent,dite_eq_left (distinct y),e]

def mask {k : ℕ} (s : Finset (Fin k)) : Word := List.ofFn (fun i => decide (i ∈ s))

theorem degree (input : Fits r u) (H : Computes r u (digits h))
    (V : Computes r u (fun x => flags (C x)))
    (A : Computes r u (digits fun x => (a x).val)) :
    Computes r u (digits fun x => (neighbors (C x) (a x)).card) := by
  have D := room input H
  let p := fun i : Range h => i.1
  have E := adj (C := fun i => C (p i)) (a := fun i => a (p i)) (b := fun i => i.2)
    D (lift input H H) (liftWord input H V) (lift input H A) (V19CircuitProofTable.index input H)
  have S := V19RoutineProofSum.sum
    (f := fun x i => if adjacent (C x) (a x) i then 1 else 0) input H
    ((iteWord D E (number D 1) (number D 0)).output (by intros; dsimp only [digits]; split <;> rfl))
  apply numEq S
  intro x
  rw [neighbors,Finset.card_filter]

theorem expand {s : ∀ x, Finset (Fin (h x))} (input : Fits r u) (H : Computes r u (digits h))
    (V : Computes r u (fun x => flags (C x))) (S : Computes r u (fun x => mask (s x)))
    (A : Computes r u (digits fun x => (a x).val)) :
    Checks r u (fun x => a x ∈ s x ∪ Finset.univ.filter (fun v => ∃ j, j ∈ s x ∧ adjacent (C x) j v)) := by
  let p := fun i : Range h => i.1
  have D := room input H
  have I := V19CircuitProofTable.index input H
  have E := adj (C := fun i => C (p i)) (a := fun i => i.2) (b := fun i => a (p i))
    D (lift input H H) (liftWord input H V) I (lift input H A)
  have J := readBit (v := fun i j => decide (j ∈ s (p i))) (i := fun i : Range h => i.2)
    D (liftWord input H S) I
  have anyHit := existsFin (p := fun x j => j ∈ s x ∧ adjacent (C x) j (a x))
    input H (V19RoutineProofPredicate.and D J E)
  have hit := readBit (v := fun x i => decide (i ∈ s x)) (i := a) input S A
  apply (byBit input hit (literal input [true]) anyHit).output
  intro x
  by_cases hx : a x ∈ s x <;> simp [hx]

theorem reach (input : Fits r u) (H : Computes r u (digits h))
    (V : Computes r u (fun x => flags (C x)))
    (A : Computes r u (digits fun x => (a x).val)) :
    Computes r u (fun x => mask (reachable (C x) (a x) (h x))) := by
  let f := fun x j => mask (reachable (C x) (a x) j)
  let p := fun i : Range h => i.1
  have init : Computes r u (fun x => f x 0) := by
    apply bits (g := fun x i => decide (i ∈ reachable (C x) (a x) 0)) input H
    apply transfer (natEq (room input H) (V19CircuitProofTable.index input H) (lift input H A))
    intro i
    simp [reachable,Fin.ext_iff]
  have bound : Fits (source h r) (V19RoutineProofFold.state h f) :=
    ((size input H).restrict p).mono (by intro i; simp [V19RoutineProofFold.state,mask,f,p])
  apply V19RoutineProofFold.fold (f := f) input H init bound
  intro D U _ S
  have K := U.seq (H.restrict p)
  have G := U.seq (V.restrict p)
  let t := fun i : Range h => reachable (C (p i)) (a (p i)) i.2.val
  apply bits (g := fun i j => decide (j ∈ reachable (C (p i)) (a (p i)) (i.2.val+1))) D K
  let q := fun j : Range (fun i : Range h => h (p i)) => j.1
  exact expand (C := fun j => C (p (q j))) (s := fun j => t (q j)) (a := fun j => j.2)
    (room D K) (lift D K K) (liftWord D K G) (liftWord D K S) (V19CircuitProofTable.index D K)

theorem cycle (input : Fits r u) (H : Computes r u (digits h))
    (V : Computes r u (fun x => flags (C x))) : Bit r u (fun x => validCycle (C x)) := by
  have D := room input H
  have K := lift input H H
  have G := liftWord input H V
  have I := V19CircuitProofTable.index input H
  let p := fun i : Range h => i.1
  have F := degree (C := fun i => C (p i)) (a := fun i => i.2) D K G I
  have Two := allFin (p := fun x i => (neighbors (C x) i).card = 2) input H
    (natEq D F (number D 2))
  have R := reach (C := fun i => C (p i)) (a := fun i => i.2) D K G I
  let q := fun j : Range (fun i : Range h => h (p i)) => j.1
  have Y := readBit (v := fun j i => decide (i ∈ reachable (C (p (q j))) (q j).2 (h (p (q j)))))
    (i := fun j => j.2) (room D K) (liftWord D K R) (V19CircuitProofTable.index D K)
  have Z := allFin (p := fun x i => ∀ j, j ∈ reachable (C x) i (h x)) input H
    (allFin (p := fun i j => j ∈ reachable (C (p i)) i.2 (h (p i))) D K Y)
  have M := V19RoutineProofPredicate.not input (natLt input H (number input 3))
  apply (V19RoutineProofPredicate.and input M (V19RoutineProofPredicate.and input Two Z)).output
  intro x
  simp [validCycle,IsCycle]

end OwfCommit.V19GuardProofCycle
