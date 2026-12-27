import OwfCommit.Simulation.Randomness.Trial
import OwfCommit.Simulation.SimulatorTapeRealization

/-! A single contiguous source of fair bits for one round. The leading bit
selects the challenge guess, followed by all rank attempts and one block for
each edge in the published order. -/
namespace OwfCommit.SimulatorCoinsBits

open HamiltonianProtocol MatrixGuess
open AdaptiveFairDraw (vectorEquiv)
open SimulatorTapeRealization (splitTape)

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

abbrev ranks (n h : ℕ) := n * PermutationTapeMachine.width h

abbrev coins (P : BitProtocol) (n h : ℕ) := entries h * P.senderCoins n

abbrev width (P : BitProtocol) (n h : ℕ) := ranks n h + coins P n h + 1

def guess {w : ℕ} (x : Bits (w+1)) : Bool := x 0

def rankWord (P : BitProtocol) (n h : ℕ) (x : Bits (width P n h)) : Bits (ranks n h) :=
  ((Fin.appendEquiv (ranks n h) (coins P n h)).symm (Fin.tail x)).1

def edgeWord (P : BitProtocol) (n h : ℕ) (x : Bits (width P n h)) : Bits (coins P n h) :=
  ((Fin.appendEquiv (ranks n h) (coins P n h)).symm (Fin.tail x)).2

def decode (n h : ℕ) (x : Bits (ranks n h)) : Relabeling h :=
  PermutationTapeMachine.run h (List.ofFn (splitTape h n x))

def perm (P : BitProtocol) (n h : ℕ) (x : Bits (width P n h)) : Relabeling h :=
  decode n h (rankWord P n h x)

def tapes (P : BitProtocol) (n h : ℕ) (x : Bits (width P n h)) : TapeVector P n h :=
  vectorEquiv P n h (edgeWord P n h x)

def layout (P : BitProtocol) (n h : ℕ) :
    Bits (width P n h) ≃ Bool × Bits (ranks n h) × TapeVector P n h :=
  (Fin.consEquiv (fun _ : Fin (width P n h) => Bool)).symm.trans
    (Equiv.prodCongr (Equiv.refl _) ((Fin.appendEquiv (ranks n h) (coins P n h)).symm.trans
      (Equiv.prodCongr (Equiv.refl _) (vectorEquiv P n h))))

theorem layout_apply (P : BitProtocol) (n h : ℕ) (x : Bits (width P n h)) :
    layout P n h x = (guess x,rankWord P n h x,tapes P n h x) := rfl

theorem parts (P : BitProtocol) (n h : ℕ) (x : Bits (width P n h)) :
    List.ofFn x = guess x :: (List.ofFn (rankWord P n h x) ++ List.ofFn (edgeWord P n h x)) := by
  rw [List.ofFn_succ]
  exact congrArg (List.cons (guess x)) (List.ofFn_add (f := Fin.tail x))

theorem tapes_get (P : BitProtocol) (n h : ℕ) (x : Bits (width P n h))
    (i : Fin (entries h)) (j : Fin (P.senderCoins n)) :
    tapes P n h x ((edgeOrder h).get i) j = edgeWord P n h x (finProdFinEquiv (i,j)) :=
  AdaptiveFairDraw.vectorEquiv_at ..

/-- Reading all attempts, including ignored suffixes, preserves the exact law
of the early-exit sampler, also at zero attempts and at zero rank width. -/
theorem decode_law (n h : ℕ) :
    (PMF.uniformOfFintype (Bits (ranks n h))).map (decode n h) = PermutationDecoder.fromBits h n := by
  have same : decode n h = SimulatorTapeRealization.decodeTape h n := by
    funext x
    exact (PermutationGateWord.runByGates_correct _ _).symm
  rw [same,SimulatorTapeRealization.decodeTape_law]

end OwfCommit.SimulatorCoinsBits
