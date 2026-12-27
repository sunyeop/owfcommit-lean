import OwfCommit.Circuits.Arithmetic.Coord

/-! Uniform iteration over program and data wires in physical order. -/
namespace OwfCommit.GateArithmeticLayout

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
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n a b : X → ℕ} {u : X → Word} {f g : X → List Raw}

abbrev Cells (n : X → ℕ) := Range (fun x => n x+1)

theorem emit (input : Fits r u) (N : Computes r u (digits n)) (P : Program)
    (body : ∀ x, Fin (width P (n x)) → List Raw)
    (labelsOk : ∀ q, Renders r u (fun x => body x (coord P (n x) (pc q))))
    (cellOk : ∀ k flag, Renders (source (fun x => n x+1) r) (extended (fun x => n x+1) u)
      (fun i => body i.1 (coord P (n i.1) (cell k i.2 flag)))) :
    Renders r u (fun x => (List.finRange (width P (n x))).flatMap (body x)) := by
  simp only [enumerate]
  apply concat input
  · exact fixedTable input (labels P) _ labelsOk
  · apply fixedTable input (banks P)
    intro k
    have S := plus input N (number input 1)
    apply GateArithmeticTable.loop input S
    unfold Each
    exact fixedTable (room input S) flags _ (cellOk k)

theorem before (input : Fits r u) (A : Computes r u (digits a)) (B : Computes r u (digits b))
    (Y : Renders r u f) (N : Renders r u g) :
    Renders r u (fun x => if a x < b x then f x else g x) := by
  apply (GateArithmeticPacket.select input (minus input B A) Y N).output
  intro x
  simp only [show 0 < b x - a x ↔ a x < b x by omega]

theorem atMost (input : Fits r u) (A : Computes r u (digits a)) (B : Computes r u (digits b))
    (Y : Renders r u f) (N : Renders r u g) :
    Renders r u (fun x => if a x ≤ b x then f x else g x) := by
  apply (before input A (plus input B (number input 1)) Y N).output
  intro x
  simp only [Nat.lt_succ_iff]

theorem whenSame (input : Fits r u) (A : Computes r u (digits a)) (B : Computes r u (digits b))
    (Y : Renders r u f) (N : Renders r u g) :
    Renders r u (fun x => if a x = b x then f x else g x) := by
  apply (before input A B N (before input B A N Y)).output
  intro x
  split_ifs <;> first | rfl | omega

end OwfCommit.GateArithmeticLayout
