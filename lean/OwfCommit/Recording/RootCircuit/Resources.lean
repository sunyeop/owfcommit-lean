import OwfCommit.Recording.RootCircuit.Bound
import OwfCommit.Recording.GuessCircuit.Span
import OwfCommit.Machines.WordAlgorithms.Growth

/-! The end-of-trial input budget grows polynomially with the available
input and public schedule, independently of measured outcomes. -/
namespace OwfCommit.RootCircuitBound

open StackProgramCode WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin
open FairTapeMachine (WidthCode)
open IndexedWireHash (Code)
open PublicHashKey (Index)
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n l : X → ℕ} {u : X → Word}
  {F : NativeTargetHash.Family} {d : ℕ → ℕ} {I : Index F} {f : FunctionFamily d}
  (C : Code I) (W : WidthCode d) (A : SenderMachine.Program)

include C W in
theorem cap_poly (input : Fits r u) (N : Computes r u (digits n)) (L : Poly r l) :
    Poly r (fun x => cap I f A (n x) (l x)) := by
  have M := size input N
  have B := GuessCircuitSpan.budget C W A M
  have R := GuessCircuitSpan.replies C W M
  have P := size input (HonestImplementationPrograms.build f C W input N).total
  have top := ((const _ 2).mul L).add (const _ 2)
  have move := ((const _ 16).add ((const _ 4).mul L)).add ((const _ 4).mul R)
  exact (((top.add move).add L).add B).add (P.mul B)

end
end OwfCommit.RootCircuitBound
