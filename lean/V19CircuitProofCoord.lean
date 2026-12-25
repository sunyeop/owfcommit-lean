import V19CircuitProofClause
import V19ReversibleTransducerStep

/-! Row-major enumeration of all machine wires using fixed tables and one dynamic cell index. -/
namespace OwfCommit.V19CircuitProofCoord

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19FiniteGateSet V19PhaseProofBits
open V19GateStream (unary)
open V19CircuitProofPacket
open V19UniformWordMachine V19CircuitProofLogic
open V19ReversibleTransducerStep (Label Stack Bank Wire width coord pc cell outputBank clockBank)
open V19ReversibleTransducerLogic (Test)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.V19ReversibleTransducerStep.bankCoord from V19ReversibleTransducerStep

theorem split {a b : ℕ} (f : Fin (a+b) → List Raw) :
    (List.finRange (a+b)).flatMap f =
      (List.finRange a).flatMap (fun i => f (Fin.castAdd b i)) ++
      (List.finRange b).flatMap (fun j => f (Fin.natAdd a j)) := by
  rw [List.flatMap_def,← List.ofFn_eq_map,List.ofFn_add,List.flatten_append]
  simp only [List.flatMap_def,List.ofFn_eq_map]
  rfl

theorem range_mul (a b : ℕ) :
    List.finRange (a*b) = (List.finRange a).flatMap
      (fun i => (List.finRange b).map (fun j => finProdFinEquiv (i,j))) := by
  have e : List.ofFn (@id (Fin (a*b))) = List.finRange (a*b) := by
    simp [List.ofFn_eq_map]
  rw [← e,List.ofFn_mul,List.flatMap_def,← List.ofFn_eq_map]
  congr 2
  funext i
  rw [← List.ofFn_eq_map]
  apply congrArg List.ofFn
  funext j
  apply Fin.ext
  change i.val*b+j.val = j.val+b*i.val
  ring

theorem product {a b : ℕ} (f : Fin (a*b) → List Raw) :
    (List.finRange (a*b)).flatMap f =
      (List.finRange a).flatMap (fun i => (List.finRange b).flatMap
        (fun j => f (finProdFinEquiv (i,j)))) := by
  rw [range_mul,List.flatMap_assoc]
  simp only [List.flatMap_map]

def labels (P : Program) :=
  (List.finRange (P.extraLabels+2)).map (finSuccEquiv (P.extraLabels+1))

def banks (P : Program) := (List.finRange (P.extraStacks+3)).map (OwfCommit.V19ReversibleTransducerStep.bankCoord P).symm

def flags := (List.finRange 2).map finTwoEquiv

theorem enumerate (P : Program) (cap : ℕ) (f : Fin (width P cap) → List Raw) :
    (List.finRange (width P cap)).flatMap f =
    (labels P).flatMap (fun q => f (coord P cap (pc q))) ++
    (banks P).flatMap (fun k => (List.finRange (cap+1)).flatMap
      (fun i => flags.flatMap fun b => f (coord P cap (cell k i b)))) := by
  rw [split,product]
  simp only [labels,banks,flags,List.flatMap_map]
  congr 1
  · apply List.flatMap_congr
    intro i _
    simp only [pc,coord,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,Equiv.symm_apply_apply]
    rfl
  · apply List.flatMap_congr
    intro k _
    rw [product]
    apply List.flatMap_congr
    intro i _
    apply List.flatMap_congr
    intro b _
    simp only [cell,coord,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inr,
      Equiv.prodCongr_apply,Prod.map,Equiv.refl_apply,Equiv.apply_symm_apply,Equiv.symm_apply_apply]
    rfl

def pcIndex (P : Program) (q : Option (Label P)) : ℕ :=
  ((finSuccEquiv (P.extraLabels+1)).symm q).val

def offset (P : Program) (cap : ℕ) (k : Bank P) (i : ℕ) (b : Bool) :=
  P.extraLabels+2+((finTwoEquiv.symm b).val+2*i + (cap+1)*2*(OwfCommit.V19ReversibleTransducerStep.bankCoord P k).val)

theorem pc_index (P : Program) (cap : ℕ) (q : Option (Label P)) :
    (coord P cap (pc q)).val = pcIndex P q := rfl

theorem cell_index (P : Program) (cap : ℕ) (k : Bank P) (i : Fin (cap+1)) (b : Bool) :
    (coord P cap (cell k i b)).val = offset P cap k i.val b := rfl

variable {X : Type} {r n i : X → ℕ} {u : X → Word}

theorem location (input : Fits r u) (N : Computes r u (digits n)) (P : Program)
    (k : Bank P) (I : Computes r u (digits i)) (b : Bool) :
    Computes r u (digits fun x => offset P (n x) k (i x) b) := by
  have two := number input 2
  have rows := times input (times input (plus input N (number input 1)) two)
    (number input (OwfCommit.V19ReversibleTransducerStep.bankCoord P k).val)
  exact plus input (number input (P.extraLabels+2))
    (plus input (plus input (number input (finTwoEquiv.symm b).val) (times input two I)) rows)

theorem wires (input : Fits r u) (N : Computes r u (digits n)) (P : Program) :
    Computes r u (digits fun x => width P (n x)) :=
  plus input (number input (P.extraLabels+2)) (times input (number input (P.extraStacks+3))
    (times input (plus input N (number input 1)) (number input 2)))

end OwfCommit.V19CircuitProofCoord
