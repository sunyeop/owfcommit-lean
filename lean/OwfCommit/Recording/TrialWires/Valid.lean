import OwfCommit.Recording.TrialWires.Build
import OwfCommit.Recording.TrialSubspace.Slot

/-! Assemble the trial, its dilation on the two live registers, and the
estimator with a common slot allocation. -/
namespace OwfCommit.TrialWireValid

open ClassicalInteraction Matrix RepairOperation TrialSubspace
open OpeningControlledGate (Word)
open InstrumentDilation (workspace)
open TrialWireLayout (slot slot_blank Recorded wires)
open TrialWireNested (Tag both inner outer both_blank)
open TrialWireGate (budget)
open TrialWireBuild (joint firstRun secondRun firstExact secondExact move)
open CoherentSimulationPad (port zeros)
open OpeningNativeControl (encoding)
open scoped Classical

noncomputable section
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq Z]
    {p d j k m : ℕ}

abbrev size (p j k : ℕ) := 2^(p+j+2+(k+2))

def start (dim : 2^p = d) (j k : ℕ) : Fin d ↪ Fin (size p j k) :=
  ((port dim (zeros j)).trans (encoding false)).trans
    (port (p := p+j+2) rfl (zeros (k+2)))

variable (J : Instrument X d) (E : Instrument Y d) (dim : 2^p = d)
    (t : Tag J j) (u : Tag E k)
    (W : Word (p+j)) (A : Word (p+k))
    (timeJ : budget W (wires p j) ≤ m) (timeE : budget A (wires p k) ≤ m)
    (coarse : Run Z (size p j k) m 1)
    (test : Run Bool (size p j k) m 1)
    (check : Z → Run Bool (size p j k) m 1)
    (eraseE eraseJ : Run Unit (size p j k) m 1)

abbrev live (k : ℕ) := TrialWireNested.trial J (slot J dim t) k

theorem live_blank (i : Fin d) : live J dim t k (blank J i) = start dim j k i := by
  change port (p := p+j+2) rfl (zeros (k+2))
      (slot J dim t (finProdFinEquiv (i,InstrumentDilation.blank J))) = _
  rw [slot_blank]
  rfl

def components : Components Z (size p j k) m where
  trial := firstRun p j k W timeJ
  read := coarse
  estimate := secondRun p j k A timeE
  test := test
  before := firstRun p j k W timeJ
  observedTest := check
  after := firstRun p j k W timeJ
  eraseEstimate := eraseE
  eraseTrial := eraseJ

theorem valid (read : Fin (localDim J) → Z) (accept : Y → Bool)
    (recJ : Recorded J dim t W) (recE : Recorded E dim u A)
    (report : Reads (live J dim t k) read coarse)
    (good : Reads (both J E dim t u) (accepted (joint J E) accept) test)
    (checkZ : ∀ z, Reads (both J E dim t u) (matchesBlank (joint J E) read z) (check z))
    (resetE : Resets (live J dim t k) (both J E dim t u) eraseE)
    (resetJ : Resets (start dim j k) (live J dim t k) eraseJ) :
    Valid J (joint J E) read accept (start dim j k) (live J dim t k)
      (both J E dim t u) (components W A timeJ timeE coarse test check eraseE eraseJ) where
  blankJ := live_blank J dim t
  blankI := both_blank J E dim t u
  trial := firstExact J E dim t u W recJ timeJ
  coarse := report
  estimate := secondExact J E dim t u A recE timeE
  test := good
  observedTest := checkZ
  move := move J E dim t u W recJ timeJ
  eraseEstimate := resetE
  eraseTrial := resetJ

end
end OwfCommit.TrialWireValid
