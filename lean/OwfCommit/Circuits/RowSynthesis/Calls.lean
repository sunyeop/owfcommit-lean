import OwfCommit.Circuits.RowSynthesis.Frames
import OwfCommit.Circuits.RowSynthesis.Lenses
import OwfCommit.Circuits.RowSynthesis.Zero

/-! The eight phase calls of a row operation. The row and history
wire numbers are fixed by the word. The target can either be supplied
classically or read from the still-coherent Record register. -/
namespace OwfCommit.RowSynthesisCalls

open RowSynthesisCoin RowSynthesisField RowSynthesisFrames RowSynthesisLenses
open RowSynthesisRequest HeavyParentInstrument
open RowSynthesisPacket (Packet literals projection twist gridMark)
open PhaseProbeLoad (Address)
open PhaseProbeEndpoint (suite)
open RowOperatorSpec (Setup)
open RowSynthesisRepeat (zero)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000

def goal (p j w : ℕ) (c : Coin) (n k : ℕ) (o : Option (Bits (w+1))) :
    Packet (p+j+total w c.bits n k+2) :=
  match o with
  | some y => literals (List.ofFn y)
  | none => span p j (target w c.bits n k)

section
variable (p j w : ℕ) (c : Coin) (n k : ℕ)
local notation "t" => total w c.bits n k
local notation "δ" => p+j+t+2

def ballot : Request δ :=
  ⟨suite.voteMachine.plain,span p j (votes w c.bits n k)⟩

def compareGrid : Request δ :=
  ⟨suite.gridMachine.plain,gridMark c k (span p j (history w c.bits n k))
    (span p j ((more k 1).trans (finalGrid w c.bits n k)))
    (atWire p j (finalGrid w c.bits n k (Fin.natAdd k (0:Fin 1))))⟩

def clearLabel (l : Address δ) : Request δ :=
  RowSynthesisZero.call true l (atWire p j (selector w c.bits n k 0)) (span p j (active w c.bits n k))

def clearChoice (l : Address δ) : Request δ :=
  RowSynthesisZero.call false l (Sum.inl false) (span p j (selector w c.bits n k))

def clearRow (l : Address δ) : Request δ :=
  RowSynthesisZero.call false l (Sum.inl false) (span p j (probe w c.bits n k))

def enableVote (i : Fin n) : Address δ := atWire p j (votes w c.bits n k i)

def enableRecord (i : Fin n) : Address δ := atWire p j (history w c.bits n k i)

end

variable {w d p j : ℕ} {Q : Type} {P : Bits w → Program (Option (Bool × Q)) d}
variable (S : Setup P p j) (c : Coin) (n k : ℕ)
local notation "t" => total w c.bits n k
local notation "δ" => p+j+t+2

def initial : Request δ :=
  ⟨suite.twistMachine.plain,twist (literals (List.ofFn (zero (w+1))))
    (span p j (fourier w c.bits n k)) (output S)⟩

def testTwist (l : Address δ) : Request δ :=
  Request.gated suite.twistMachine false l (Sum.inl false)
    (twist (span p j (target w c.bits n k)) (span p j (probe w c.bits n k)) (output S))

def check (o : Option (Bits (w+1))) (l : Address δ) : Request δ :=
  Request.gated suite.projectionMachine false l (atWire p j (selector w c.bits n k 0))
    (projection c (goal p j w c n k o) (span p j (row w c.bits n k))
      (span p j (serial w c.bits n k)) (output S))

def capacity :=
  (ballot p j w c n k).space + (compareGrid p j w c n k).space +
  (clearLabel p j w c n k (Sum.inl false)).space + (clearChoice p j w c n k (Sum.inl false)).space +
  (clearRow p j w c n k (Sum.inl false)).space + (initial S c n k).space +
  (testTwist S c n k (Sum.inl false)).space + (check S c n k none (Sum.inl false)).space

structure Enough (pad : ℕ) : Prop where
  ballot : (ballot p j w c n k).space ≤ pad
  grid : (compareGrid p j w c n k).space ≤ pad
  label (l : Address δ) : (clearLabel p j w c n k l).space ≤ pad
  choice (l : Address δ) : (clearChoice p j w c n k l).space ≤ pad
  probe (l : Address δ) : (clearRow p j w c n k l).space ≤ pad
  initial : (initial S c n k).space ≤ pad
  twist (l : Address δ) : (testTwist S c n k l).space ≤ pad
  projection (o : Option (Bits (w+1))) (l : Address δ) : (check S c n k o l).space ≤ pad

private theorem gated_len {d : ℕ} (m : PhaseProbeEndpoint.Paired) (b : Bool)
    (u v x y : Address d) (a g : Packet d) (h : a.length = g.length) :
    (Request.gated m b u v a).space = (Request.gated m b x y g).space := by
  simp only [Request.space,Request.gated,RowSynthesisPacket.control,RowSynthesisPacket.join,
    RowSynthesisPacket.pack,List.length_append,List.length_cons,List.length_nil,h]

private theorem goal_len (p j w : ℕ) (c : Coin) (n k : ℕ) (o : Option (Bits (w+1))) :
    (goal p j w c n k o).length = w+1 := by
  cases o <;> simp [goal,literals,span,RowSynthesisPacket.fetch,RowSynthesisPacket.field]

private theorem projection_len (o : Option (Bits (w+1))) (l : Address δ) :
    (check S c n k o l).space = (check S c n k none (Sum.inl false)).space := by
  apply gated_len
  simp only [projection,RowSynthesisPacket.join,RowSynthesisPacket.pack,
    List.length_append,List.length_cons,goal_len]

theorem enough : Enough S c n k (capacity S c n k) := by
  unfold capacity
  constructor
  · omega
  · omega
  · intro l
    rw [show (clearLabel p j w c n k l).space = (clearLabel p j w c n k (Sum.inl false)).space
      from gated_len _ _ _ _ _ _ _ _ rfl]
    omega
  · intro l
    rw [show (clearChoice p j w c n k l).space = (clearChoice p j w c n k (Sum.inl false)).space
      from gated_len _ _ _ _ _ _ _ _ rfl]
    omega
  · intro l
    rw [show (clearRow p j w c n k l).space = (clearRow p j w c n k (Sum.inl false)).space
      from gated_len _ _ _ _ _ _ _ _ rfl]
    omega
  · omega
  · intro l
    rw [show (testTwist S c n k l).space = (testTwist S c n k (Sum.inl false)).space
      from gated_len _ _ _ _ _ _ _ _ rfl]
    omega
  · intro o l
    rw [projection_len S c n k o l]
    omega

end
end OwfCommit.RowSynthesisCalls
