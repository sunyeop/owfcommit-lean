import V19SlotProofFinish

/-! Explicit active-slot controller, shared between the semantic and uniform proofs. -/
namespace OwfCommit.V19GaugeProof

open ClassicalInteraction V19MotionProof
open V19OpeningControlledGate (Word)
open V19SlotProofCopy (readRun eraseRun)
open V19SlotProofCompare (check cost)
open V19SlotProofValid (live start size components)
open V19SlotProofLayout (slot Recorded wires)
open V19SlotProofGate (budget)
open V19SlotProofBuild (joint)
open V19SlotProofNested (Tag both)
open V19SlotProofSpans (front back resetE resetJ)
open V19SlotProofFinish (block bit watched pattern AcceptBit CoarseBits goodExact observedExact coarseExact)
open scoped Classical

noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {p j k d m n : ℕ} {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq Z]
    (J : Instrument X d) (E : Instrument Y d) (dim : 2^p = d)
    (t : Tag J j) (u : Tag E k) (read : Fin (localDim J) → Z) (accept : Y → Bool)
    (code : Z ↪ Bits n) (decode : Bits n → Z) (r : Fin n ↪ Fin j) (a : Fin k)
    (W : Word (p+j)) (A : Word (p+k))

private theorem small {n m : ℕ} (h : cost (n+1) ≤ m) : n ≤ m := by
  unfold cost at h
  omega

private theorem room {k m : ℕ} (h : 2*(k+2) ≤ m) : 2 ≤ m := by omega

def make (timeJ : budget W (wires p j) ≤ m) (timeE : budget A (wires p k) ≤ m)
    (freeJ : 2*(j+2) ≤ m) (freeE : 2*(k+2) ≤ m) (time : cost (n+1) ≤ m) :
    Components Z (size p j k) m :=
  components W A timeJ timeE (readRun (block p k r) decode (small time))
    (readRun (bit p j a) (fun b : Bits 1 => b 0) ((by decide : 1 ≤ 2).trans (room freeJ)))
    (fun z => check (watched p k r) (pattern (code z)) time (room freeE))
    (eraseRun (back p j k) freeE) (eraseRun (front p j k) freeJ)

theorem make_valid (recJ : Recorded J dim t W) (recE : Recorded E dim u A)
    (inverse : ∀ z, decode (code z) = z) (values : CoarseBits J t read code r)
    (verdict : AcceptBit J E u accept a)
    (timeJ : budget W (wires p j) ≤ m) (timeE : budget A (wires p k) ≤ m)
    (freeJ : 2*(j+2) ≤ m) (freeE : 2*(k+2) ≤ m) (time : cost (n+1) ≤ m) :
    Valid J (joint J E) read accept (start dim j k) (live J dim t k) (both J E dim t u)
      (make code decode r a W A timeJ timeE freeJ freeE time) := by
  have space : 2 ≤ m := by omega
  have within : n ≤ m := by unfold cost at time; omega
  have one : 1 ≤ m := by omega
  exact V19SlotProofValid.valid J E dim t u W A timeJ timeE _ _ _ _ _ read accept recJ recE
    (coarseExact J dim t read code decode r within inverse values)
    (goodExact J E dim t u accept a one verdict)
    (observedExact J E dim t u read code r time space values)
    (resetE J E dim t u freeE) (resetJ J dim t freeJ)

end
end OwfCommit.V19GaugeProof
