import OwfCommit.Circuits.Arithmetic.Layout
import OwfCommit.OneWayness.ReversibleOWFReadout

/-! Uniform generation of the halt, length and data controls for a fixed-width XOR result. -/
namespace OwfCommit.GateArithmeticRead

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
open ReversibleOWFReadout (readout)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r a n k t s d : X → ℕ} {u : X → Word}

theorem eachBit (input : Fits r u) (P : Program) (A : Computes r u (digits a))
    (N : Computes r u (digits n)) (K : Computes r u (digits k))
    (T : Computes r u (digits t)) (S : Computes r u (digits s)) (i : ∀ x, Fin (k x))
    (I : Computes r u (digits fun x => (i x).val)) :
    Renders r u (fun x => column (a x) (t x) (s x) (readout P (n x) (k x) (i x))) := by
  have last := minus input K (number input 1)
  have pc := plus input A (number input (pcIndex P none))
  have prev := plus input A (location input N P (outputBank P) last false)
  have next := plus input A (location input N P (outputBank P) K false)
  have data := plus input A (location input N P (outputBank P) (minus input last I) true)
  have go := GateArithmeticClause.read input T S pc prev next data
  apply (atMost input K N go (fixed input [])).output
  intro x
  by_cases h : k x ≤ n x
  · simp only [readout,dite_eq_left h,ite_eq_left h,column,List.flatMap_singleton]
    rfl
  · simp only [readout,dite_eq_right h,ite_eq_right h,column,List.flatMap_nil]

theorem finalLayer (input : Fits r u) (P : Program) (A : Computes r u (digits a))
    (N : Computes r u (digits n)) (K : Computes r u (digits k))
    (D : Computes r u (digits d)) (S : Computes r u (digits s)) :
    Renders r u (fun x => layer (a x) (d x) (s x) (readout P (n x) (k x))) := by
  unfold layer
  apply GateArithmeticTable.loop input K
  have h := room input K
  have pos := GateArithmeticTable.index input K
  exact eachBit h P (lift input K A) (lift input K N) (lift input K K)
    (plus h (lift input K D) pos) (lift input K S) (fun i => i.2) pos

end OwfCommit.GateArithmeticRead
