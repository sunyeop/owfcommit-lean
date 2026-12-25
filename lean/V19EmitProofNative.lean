import V19EmitProofLayout
import V19PivotProof
import V19QueryProofBinary
import V19EmitProofRows
import V19PropagateProofCode

/-! The concrete two-send pivot supplies all sender columns. Its
clock, control, and public transcript determine the row layout. The
precision schedule contributes only polynomially many probe and grid
states to the uniform arithmetic. -/
namespace OwfCommit.V19EmitProofNative

open ClassicalInteraction
open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofJoin V19RoutineProofMul
open V19RoutineProofGrowth (Poly)
open V19RoutineProofSum (logTwo)
open V19EmitProofLayout V19EmitProofCoin V19EmitProofBudget
open V19RoutineProofHistory (History)
open V19PivotProofView (Fields mem)
open V19PublicKey (Index)
open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)
open V19UniformSender (Program)
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r : X → ℕ} {u : X → Word}
    {z : X → Fields} {c : X → Coin} {b : X → ℕ}

structure Inputs (r : X → ℕ) (u : X → Word) (z : X → Fields) : Prop where
  input : Fits r u
  security : Num r u (fun x => (z x).n)
  offset : Num r u (fun x => (z x).offset)
  position : Num r u (fun x => (z x).pos)
  row : Num r u (fun x => (z x).w)
  transcript : History r u (fun x => (z x).t)
  control : Computes r u (fun x => (z x).ctrl)

structure Accuracy (r : X → ℕ) (u : X → Word) (c : X → Coin) (b : X → ℕ) : Prop where
  flips : Num r u (fun x => (c x).flips)
  total : Num r u (fun x => (c x).total)
  inverse : Num r u b
  positive (x : X) : 0 < b x

variable (R : Accuracy r u c b)
include R in
theorem Accuracy.samples (input : Fits r u) :
    Num r u (fun x => probes (c x) (b x)) :=
  times input (times input (number input 4) R.total) (power input R.inverse 2)

include R in
theorem Accuracy.dyadic (input : Fits r u) :
    Num r u (fun x => 2^width (c x) (b x)) := by
  have H := R.samples input
  have bound := (V19RoutineProofGrowth.const r 2).mul (size input H)
  exact V19QueryProofBinary.power input (logTwo input H)
    (bound.mono fun x => grid_hi (c x) (R.positive x))

theorem calibrated_accuracy (cfg : V19CHVDiscreteCut.Parameters) {q m n : X → ℕ}
    (hq : ∀ x, 0 < q x) (t : ℕ) (input : Fits r u)
    (Q : Num r u q) (M : Num r u m) (N : Num r u n) :
    Accuracy r u (fun x => calibrated cfg (q x) (hq x))
      (fun x => V19PropagateProof.precision (m x) (n x) t) := by
  have one := number input 1
  refine ⟨number input _,times input (number input _) Q,?_,
    fun x => V19PropagateProof.precision_pos _ _ _⟩
  exact times input (times input (number input 8) (plus input M one))
    (power input (plus input N one) t)

variable {d : ℕ → ℕ} {f : FunctionFamily d} {F : NativeTargetHash.Family} {I : Index F}
    (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (P : BitProtocol) (A : Program)

def design (z : Fields) (c : Coin) (b : ℕ) : Design where
  d := (V19UniformSender.interpreter.circuit P A z.n).memory
  w := z.w
  p := mem A z
  j := V19PivotProof.size hf C W P A z
  Q := V19CHVWireOracle.Coordinate (V19UniformSender.interpreter.circuit P A z.n)
  P := V19PivotProof.row (I := I) (f := f) P A z
  setup := V19PivotProof.prep hf C W P A z
  c := c
  n := probes c b
  k := width c b

variable (H : Inputs r u z)

include H R in
theorem sizes :
    Sizes r u (fun x => design hf C W P A (z x) (c x) (b x)) ∧
    Sender r u (fun x => design hf C W P A (z x) (c x) (b x)) := by
  obtain ⟨J,G⟩ := V19PivotProof.uniform hf C W P A z H.input H.security H.offset H.position
    H.row H.transcript H.control
  have M := (V19SendProofCode.initial A H.input H.security).1
  have N := R.samples H.input
  exact ⟨⟨H.input,M,J,number H.input 0,H.row,R.total,R.flips,N,
    logTwo H.input N,R.dyadic H.input⟩,G⟩

end
end OwfCommit.V19EmitProofNative
