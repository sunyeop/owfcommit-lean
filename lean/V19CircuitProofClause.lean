import V19CircuitProofTable
import V19CircuitProofLogic

/-! Emit each control pattern used by initialization, a machine tick and fixed-width readout. -/
namespace OwfCommit.V19CircuitProofClause

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19FiniteGateSet V19PhaseProofBits
open V19GateStream (unary)
open V19CircuitProofPacket
open V19CircuitProofBorrow V19CircuitProofLogic
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r t s a b c d : X → ℕ} {u : X → Word} {f g : X → List Raw}

theorem double (input : Fits r u) (A : Renders r u f) (B : Renders r u g) :
    Renders r u (fun x => twice (f x) (g x)) :=
  concat input (concat input (concat input A B) A) B

theorem allThree (input : Fits r u) (T : Computes r u (digits t)) (S : Computes r u (digits s))
    (A : Computes r u (digits a)) (B : Computes r u (digits b)) (C : Computes r u (digits c)) :
    Renders r u (fun x => three (a x) (b x) (c x) (t x) (s x)) :=
  double input (tGate input A B S) (tGate input S C T)

theorem allFour (input : Fits r u) (T : Computes r u (digits t)) (S : Computes r u (digits s))
    (A : Computes r u (digits a)) (B : Computes r u (digits b)) (C : Computes r u (digits c))
    (D : Computes r u (digits d)) :
    Renders r u (fun x => four (a x) (b x) (c x) (d x) (t x) (s x)) :=
  double input (allThree input S T A B C) (tGate input S D T)

theorem complement (input : Fits r u) (F : Renders r u f) (A : Computes r u (digits a)) :
    Renders r u (fun x => [.x (a x)] ++ f x ++ [.x (a x)]) :=
  concat input (concat input (xGate input A) F) (xGate input A)

theorem none (input : Fits r u) (T : Computes r u (digits t)) (s : X → ℕ) :
    Renders r u (fun x => clause (t x) (s x) []) :=
  xGate input T

theorem one (input : Fits r u) (T : Computes r u (digits t)) (s : X → ℕ)
    (A : Computes r u (digits a)) :
    Renders r u (fun x => clause (t x) (s x) [(a x,true)]) :=
  cGate input A T

theorem two (input : Fits r u) (T : Computes r u (digits t)) (s : X → ℕ)
    (A : Computes r u (digits a)) (B : Computes r u (digits b)) (bit : Bool) :
    Renders r u (fun x => clause (t x) (s x) [(a x,true),(b x,bit)]) := by
  cases bit
  · exact complement input (tGate input A B T) B
  · exact tGate input A B T

theorem head (input : Fits r u) (T : Computes r u (digits t)) (S : Computes r u (digits s))
    (A : Computes r u (digits a)) (B : Computes r u (digits b)) (C : Computes r u (digits c))
    (bit : Bool) :
    Renders r u (fun x => clause (t x) (s x) [(a x,true),(b x,true),(c x,bit)]) := by
  cases bit
  · exact complement input (allThree input T S A B C) C
  · exact allThree input T S A B C

theorem read (input : Fits r u) (T : Computes r u (digits t)) (S : Computes r u (digits s))
    (A : Computes r u (digits a)) (B : Computes r u (digits b)) (C : Computes r u (digits c))
    (D : Computes r u (digits d)) :
    Renders r u (fun x => clause (t x) (s x) [(a x,true),(b x,true),(c x,false),(d x,true)]) :=
  complement input (allFour input T S A B C D) C

end OwfCommit.V19CircuitProofClause
