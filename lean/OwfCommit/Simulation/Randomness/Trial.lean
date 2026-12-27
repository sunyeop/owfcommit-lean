import OwfCommit.Circuits.AdaptiveControl.AdaptiveVerifierTree

/-! Deterministic simulator data for a matched round. Each edge is assigned
one sender tape before the first verifier call. The final response reads the
same tape at each disclosed edge. -/
namespace OwfCommit.SimulatorCoinsTrial

open ClassicalInteraction GuessCircuitCost HamiltonianProtocol MatrixGuess
open AdaptivePath AdaptiveVerifierProgram AdaptiveVerifierTree
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

def graph (J : Round) (guess : Bool) (π : Relabeling J.h) : Graph J.h :=
  if guess then fun e => decide (e ∈ orderedCycle π) else relabelGraph π J.graph

def finish (A : Program) (P : BitProtocol) (J : Round) (guess : Bool) (π : Relabeling J.h)
    (t : TapeVector P J.n J.h) : Context J → Tree Bool J.d :=
  if guess then closeRound A P J none (orderedCycle π) (fun e => t e.val)
  else closeRound A P J (some π) Finset.univ (fun e => t e.val)

/-- The verifier calls and the mismatch reset use the original tree semantics.
Every commitment session now starts with a specified tape. -/
def fixed (A : Program) (P : BitProtocol) (J : Round) (guess : Bool) (π : Relabeling J.h)
    (t : TapeVector P J.n J.h) : Tree Bool J.d :=
  protocol A P J (fun i => graph J guess π ((edgeOrder J.h).get i))
    (fun i => some (t ((edgeOrder J.h).get i))) (List.finRange (entries J.h))
    (History.start J.h,false) (finish A P J guess π t)

end
end OwfCommit.SimulatorCoinsTrial
