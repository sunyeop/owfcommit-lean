import V19CircuitProofTick
import V19CircuitProofInit
import V19CircuitProofRead
import V19CircuitProofSchedule
import V19CircuitProofXor

/-! One finite gate generator for every fixed stack program with computable input width, output width and clock. -/
namespace OwfCommit.V19CircuitProofEmit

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
open V19CircuitProofSchedule
open V19ReversibleTransducerSchedule (Network)
open V19ReversibleTransducerStep (clauses)
open V19ReversibleOWFReadout (readout)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r m n k t : X → ℕ} {u : X → Word}

def machineNet (P : Program) {m : ℕ} (n k : ℕ) (initial : Fin (width P n) → List (Test m)) :
    Network m (width P n) k :=
  ⟨initial,clauses P n,readout P n k⟩

theorem uniform (input : Fits r u) (P : Program) (M : Computes r u (digits m))
    (N : Computes r u (digits n)) (K : Computes r u (digits k)) (T : Computes r u (digits t))
    (initial : ∀ x, Fin (width P (n x)) → List (Test (m x)))
    (arity : ∀ x j v, v ∈ initial x j → v.literals.length ≤ 4)
    (first : Renders r u (fun x => layer 0 (m x) (spare (m x) (width P (n x)) (k x) (t x))
      (initial x))) :
    Computes r u (fun x => V19GateStream.encode
      (block (machineNet P (n x) (k x) (initial x)) (t x))) := by
  let Z := fun x => machineNet P (n x) (k x) (initial x)
  have ar (x : X) : Arity (Z x) :=
    ⟨arity x,fun j v h => (V19ReversibleTransducerStep.clause_width P (n x) j v h).trans (by decide),
      V19ReversibleOWFReadout.readout_arity P (n x) (k x)⟩
  have W := wires input N P
  have O := plus input M (times input (plus input T (number input 1)) W)
  have S := plus input O K
  have Q := plus input S (number input 1)
  have work : Renders r u (fun x => steps (Z x) (t x) (t x)) := by
    unfold steps
    apply V19CircuitProofTable.loop input T
    have h := room input T
    have j := V19CircuitProofTable.index input T
    have pos := lift input T M
    have w := lift input T W
    have a := plus h pos (times h j w)
    have b := plus h pos (times h (plus h j (number h 1)) w)
    exact V19CircuitProofTick.tick h P a (lift input T N) b (lift input T S)
  have forward : Renders r u (fun x => history (Z x) (t x)) := concat input first work
  have exitWords : Renders r u (fun x => result (Z x) (t x)) :=
    V19CircuitProofRead.finalLayer input P (plus input M (times input T W)) N K O S
  have fwd := cat input (cat input (V19CircuitProofPacket.addr input Q) (forward false)) (exitWords false)
  apply (cat input (cat input fwd (forward true)) (literal input [false,false,false])).output
  exact fun x => (encoding (Z x) (ar x) (t x)).symm

theorem framed (input : Fits r u) (P : Program) (M : Computes r u (digits m))
    (T : Computes r u (digits t)) (K : Computes r u (digits k)) :
    Computes r u (fun x => V19GateStream.encode
      (block (V19CircuitProofXor.network P (m x) (m x+t x) (k x)) (t x))) := by
  have B := times input (number input 2) M
  have cap := plus input M T
  apply uniform input P B cap K T
    (fun x => V19ReversibleTransducerIO.«initialize» P (m x) (m x+t x))
  · exact fun x j v h =>
      (V19ReversibleTransducerIO.initialize_arity P (m x) (m x+t x) j v h).trans (by decide)
  · exact V19CircuitProofInit.initial input P M cap B _

theorem clock (input : Fits r u) (N : Computes r u (digits n)) (M : Machine) :
    Computes r u (digits fun x => M.fuel (n x)) :=
  V19RoutineProofMul.fuel input N M.coefficient M.degree

theorem release {v : X → Word} (input : Fits r u) (A : Computes r u v) :
    ∃ M : Machine, ∀ x, Outputs M (r x) (u x) (v x) :=
  V19RoutineProofRelease.machine A (fits_of_computes A input)

end OwfCommit.V19CircuitProofEmit
