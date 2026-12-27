import OwfCommit.Circuits.Arithmetic.Layout

/-! Generate the guards for each instruction, including all three possible outcomes of a pop. -/
namespace OwfCommit.GateArithmeticControl

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open FiniteGateSet RewindCompilerBits
open GateStream (unary)
open GateArithmeticPacket
open UniformWordMachine GateArithmeticLogic
open ReversibleTransducerStep (Label Stack Bank Wire width coord pc cell outputBank clockBank)
open ReversibleTransducerLogic (Test)
open GateArithmeticCoord GateArithmeticTable
open GateArithmeticLayout
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.ReversibleTransducerStep.Condition
  OwfCommit.ReversibleTransducerStep.Condition.yes
  OwfCommit.ReversibleTransducerStep.Condition.empty
  OwfCommit.ReversibleTransducerStep.Condition.head
  OwfCommit.ReversibleTransducerStep.Condition.copy
  OwfCommit.ReversibleTransducerStep.guarded
  OwfCommit.ReversibleTransducerStep.group
  OwfCommit.ReversibleTransducerStep.rules
  OwfCommit.ReversibleTransducerStep.pcRules
  OwfCommit.ReversibleTransducerStep.when from OwfCommit.Machines.ReversibleTransducerStep

variable {X : Type} {r a n t s : X → ℕ} {u : X → Word} {P : Program}

def row (src target spare : ℕ) (q : Option (Label P)) {cap : ℕ} (c : OwfCommit.ReversibleTransducerStep.Condition P cap) :=
  clause target spare (atoms src (OwfCommit.ReversibleTransducerStep.guarded q c))

theorem conditional {α : X → Type} (input : Fits r u) (p : Prop) [Decidable p]
    (value : ∀ x, α x) (emit : ∀ x, α x → List Raw) (good : Renders r u (fun x => emit x (value x))) :
    Renders r u (fun x => (OwfCommit.ReversibleTransducerStep.when p (value x)).flatMap (emit x)) := by
  by_cases h : p
  · simp only [OwfCommit.ReversibleTransducerStep.when,ite_eq_left h,List.flatMap_singleton]
    exact good
  · simp only [OwfCommit.ReversibleTransducerStep.when,ite_eq_right h,List.flatMap_nil]
    exact fixed input []

theorem counter (input : Fits r u) (P : Program) (A : Computes r u (digits a))
    (N : Computes r u (digits n)) (T : Computes r u (digits t)) (S : Computes r u (digits s))
    (old new : Option (Label P)) :
    Renders r u (fun x => column (a x) (t x) (s x)
      (OwfCommit.ReversibleTransducerStep.group (pc (cap := n x) new) old)) := by
  have Q := plus input A (number input (pcIndex P old))
  let code := fun x (c : OwfCommit.ReversibleTransducerStep.Condition P (n x)) => row (a x) (t x) (s x) old c
  have yes (p : Prop) [Decidable p] :
      Renders r u (fun x => (OwfCommit.ReversibleTransducerStep.when p (OwfCommit.ReversibleTransducerStep.Condition.yes (P := P) (cap := n x))).flatMap (code x)) :=
    conditional input p _ code (GateArithmeticClause.one input T s Q)
  have empty (k : Stack P) (p : Prop) [Decidable p] :
      Renders r u (fun x => (OwfCommit.ReversibleTransducerStep.when p (OwfCommit.ReversibleTransducerStep.Condition.empty (cap := n x) k)).flatMap (code x)) := by
    have loc := plus input A (location input N P (.inl k) (number input 0) false)
    exact conditional input p _ code (GateArithmeticClause.two input T s Q loc false)
  have head (k : Stack P) (b : Bool) (p : Prop) [Decidable p] :
      Renders r u (fun x => (OwfCommit.ReversibleTransducerStep.when p (OwfCommit.ReversibleTransducerStep.Condition.head (cap := n x) k b)).flatMap (code x)) := by
    have valid := plus input A (location input N P (.inl k) (number input 0) false)
    have data := plus input A (location input N P (.inl k) (number input 0) true)
    exact conditional input p _ code (GateArithmeticClause.head input T S Q valid data b)
  change Renders r u (fun x => ((OwfCommit.ReversibleTransducerStep.pcRules (cap := n x) old new).map (OwfCommit.ReversibleTransducerStep.guarded old) ).flatMap (fun v => clause (t x) (s x) (atoms (a x) v)))
  simp only [List.flatMap_map]
  cases old with
  | none => exact yes (new = none)
  | some j =>
    cases e : P.table[j.val]'j.isLt with
    | halt =>
      simp only [OwfCommit.ReversibleTransducerStep.pcRules,e]
      exact yes (new = none)
    | jump dest | push _ _ dest | emit _ dest =>
      simp only [OwfCommit.ReversibleTransducerStep.pcRules,e]
      exact yes (new = some dest)
    | pop k last z o =>
      simp only [OwfCommit.ReversibleTransducerStep.pcRules,e,List.flatMap_append]
      exact concat input (concat input (empty k (new = some last))
        (head k false (new = some z))) (head k true (new = some o))

end OwfCommit.GateArithmeticControl
