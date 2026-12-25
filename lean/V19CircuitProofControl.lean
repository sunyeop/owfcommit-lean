import V19CircuitProofLayout

/-! Generate the guards for each instruction, including all three possible outcomes of a pop. -/
namespace OwfCommit.V19CircuitProofControl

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
open V19CircuitProofCoord V19CircuitProofTable
open V19CircuitProofLayout
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.V19ReversibleTransducerStep.Condition
  OwfCommit.V19ReversibleTransducerStep.Condition.yes
  OwfCommit.V19ReversibleTransducerStep.Condition.empty
  OwfCommit.V19ReversibleTransducerStep.Condition.head
  OwfCommit.V19ReversibleTransducerStep.Condition.copy
  OwfCommit.V19ReversibleTransducerStep.guarded
  OwfCommit.V19ReversibleTransducerStep.group
  OwfCommit.V19ReversibleTransducerStep.rules
  OwfCommit.V19ReversibleTransducerStep.pcRules
  OwfCommit.V19ReversibleTransducerStep.when from V19ReversibleTransducerStep

variable {X : Type} {r a n t s : X → ℕ} {u : X → Word} {P : Program}

def row (src target spare : ℕ) (q : Option (Label P)) {cap : ℕ} (c : OwfCommit.V19ReversibleTransducerStep.Condition P cap) :=
  clause target spare (atoms src (OwfCommit.V19ReversibleTransducerStep.guarded q c))

theorem conditional {α : X → Type} (input : Fits r u) (p : Prop) [Decidable p]
    (value : ∀ x, α x) (emit : ∀ x, α x → List Raw) (good : Renders r u (fun x => emit x (value x))) :
    Renders r u (fun x => (OwfCommit.V19ReversibleTransducerStep.when p (value x)).flatMap (emit x)) := by
  by_cases h : p
  · simp only [OwfCommit.V19ReversibleTransducerStep.when,ite_eq_left h,List.flatMap_singleton]
    exact good
  · simp only [OwfCommit.V19ReversibleTransducerStep.when,ite_eq_right h,List.flatMap_nil]
    exact fixed input []

theorem counter (input : Fits r u) (P : Program) (A : Computes r u (digits a))
    (N : Computes r u (digits n)) (T : Computes r u (digits t)) (S : Computes r u (digits s))
    (old new : Option (Label P)) :
    Renders r u (fun x => column (a x) (t x) (s x)
      (OwfCommit.V19ReversibleTransducerStep.group (pc (cap := n x) new) old)) := by
  have Q := plus input A (number input (pcIndex P old))
  let code := fun x (c : OwfCommit.V19ReversibleTransducerStep.Condition P (n x)) => row (a x) (t x) (s x) old c
  have yes (p : Prop) [Decidable p] :
      Renders r u (fun x => (OwfCommit.V19ReversibleTransducerStep.when p (OwfCommit.V19ReversibleTransducerStep.Condition.yes (P := P) (cap := n x))).flatMap (code x)) :=
    conditional input p _ code (V19CircuitProofClause.one input T s Q)
  have empty (k : Stack P) (p : Prop) [Decidable p] :
      Renders r u (fun x => (OwfCommit.V19ReversibleTransducerStep.when p (OwfCommit.V19ReversibleTransducerStep.Condition.empty (cap := n x) k)).flatMap (code x)) := by
    have loc := plus input A (location input N P (.inl k) (number input 0) false)
    exact conditional input p _ code (V19CircuitProofClause.two input T s Q loc false)
  have head (k : Stack P) (b : Bool) (p : Prop) [Decidable p] :
      Renders r u (fun x => (OwfCommit.V19ReversibleTransducerStep.when p (OwfCommit.V19ReversibleTransducerStep.Condition.head (cap := n x) k b)).flatMap (code x)) := by
    have valid := plus input A (location input N P (.inl k) (number input 0) false)
    have data := plus input A (location input N P (.inl k) (number input 0) true)
    exact conditional input p _ code (V19CircuitProofClause.head input T S Q valid data b)
  change Renders r u (fun x => ((OwfCommit.V19ReversibleTransducerStep.pcRules (cap := n x) old new).map (OwfCommit.V19ReversibleTransducerStep.guarded old) ).flatMap (fun v => clause (t x) (s x) (atoms (a x) v)))
  simp only [List.flatMap_map]
  cases old with
  | none => exact yes (new = none)
  | some j =>
    cases e : P.table[j.val]'j.isLt with
    | halt =>
      simp only [OwfCommit.V19ReversibleTransducerStep.pcRules,e]
      exact yes (new = none)
    | jump dest | push _ _ dest | emit _ dest =>
      simp only [OwfCommit.V19ReversibleTransducerStep.pcRules,e]
      exact yes (new = some dest)
    | pop k last z o =>
      simp only [OwfCommit.V19ReversibleTransducerStep.pcRules,e,List.flatMap_append]
      exact concat input (concat input (empty k (new = some last))
        (head k false (new = some z))) (head k true (new = some o))

end OwfCommit.V19CircuitProofControl
