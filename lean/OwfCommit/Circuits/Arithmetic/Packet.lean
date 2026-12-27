import OwfCommit.Simulation.PhaseCompiler.Bits
import OwfCommit.Machines.WordAlgorithms.Bit

/-! Uniform serialization of variable wire addresses, in forward and adjoint order. -/
namespace OwfCommit.GateArithmeticPacket

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open FiniteGateSet RewindCompilerBits
open GateStream (unary)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X Y : Type} {r a b c : X → ℕ} {u v w : X → Word} {f g : X → List Raw}

def Renders (r : X → ℕ) (u : X → Word) (f : X → List Raw) : Prop :=
  ∀ inv, Computes r u (fun x => traceBits inv (f x))

theorem cat (input : Fits r u) (A : Computes r u v) (B : Computes r u w) :
    Computes r u (fun x => v x ++ w x) :=
  WordAlgorithmRelease.append A B input (fits_of_computes A input)

theorem addr (input : Fits r u) (A : Computes r u (digits a)) :
    Computes r u (fun x => unary (a x)) := cat input A (literal input [false])

theorem Renders.output (F : Renders r u f) (e : ∀ x, f x = g x) : Renders r u g :=
  fun inv => (F inv).output fun x => congrArg (traceBits inv) (e x)

theorem Renders.restrict (F : Renders r u f) (p : Y → X) :
    Renders (fun y => r (p y)) (fun y => u (p y)) (fun y => f (p y)) :=
  fun inv => (F inv).restrict p

theorem Renders.pre (F : Renders r v f) (A : Computes r u v) : Renders r u f :=
  fun inv => A.seq (F inv)

theorem fixed (input : Fits r u) (g : List Raw) : Renders r u (fun _ => g) :=
  fun inv => literal input (traceBits inv g)

theorem concat (input : Fits r u) (A : Renders r u f) (B : Renders r u g) :
    Renders r u (fun x => f x ++ g x) := by
  intro inv
  cases inv with
  | false => exact (cat input (A false) (B false)).output fun x => (append_fwd ..).symm
  | true => exact (cat input (B true) (A true)).output fun x => (append_rev ..).symm

theorem select (input : Fits r u) (A : Computes r u (digits a))
    (F : Renders r u f) (G : Renders r u g) :
    Renders r u (fun x => if 0 < a x then f x else g x) := by
  intro inv
  apply (selectWord input A (F inv) (G inv)).output
  intro x
  dsimp only
  split <;> rfl

theorem fixedTable {α : Type} (input : Fits r u) (xs : List α) (body : X → α → List Raw)
    (F : ∀ i, Renders r u (fun x => body x i)) :
    Renders r u (fun x => xs.flatMap (body x)) := by
  induction xs with
  | nil => exact fixed input []
  | cons i xs ih => exact concat input (F i) ih

theorem xGate (input : Fits r u) (A : Computes r u (digits a)) :
    Renders r u (fun x => [.x (a x)]) := by
  intro inv
  apply (cat input (literal input [true,false,true,false,inv]) (addr input A)).output
  intro x
  rw [single]
  change _ = [true,false,true,false,inv] ++ (unary (a x) ++ [])
  rw [List.append_nil]

theorem cGate (input : Fits r u) (A : Computes r u (digits a)) (B : Computes r u (digits b)) :
    Renders r u (fun x => [.cnot (a x) (b x)]) := by
  intro inv
  apply (cat input (literal input [true,false,true,true,inv])
    (cat input (addr input A) (addr input B))).output
  intro x
  rw [single]
  change _ = [true,false,true,true,inv] ++ (unary (a x) ++ (unary (b x) ++ []))
  rw [List.append_nil]

theorem tGate (input : Fits r u) (A : Computes r u (digits a)) (B : Computes r u (digits b))
    (C : Computes r u (digits c)) :
    Renders r u (fun x => [.toffoli (a x) (b x) (c x)]) := by
  intro inv
  apply (cat input (literal input [true,true,false,false,inv])
    (cat input (addr input A) (cat input (addr input B) (addr input C)))).output
  intro x
  rw [single]
  change _ = [true,true,false,false,inv] ++
    (unary (a x) ++ (unary (b x) ++ (unary (c x) ++ [])))
  rw [List.append_nil]

end OwfCommit.GateArithmeticPacket
