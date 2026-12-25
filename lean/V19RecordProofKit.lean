import V19GaugeProofMake
import V19FreshProofSlot
import V19SourceDeviceProofTransfer

/-! Use the same pair of words for the local semantic equalities and
the finite controller. Tags witness their interpretation only. -/
namespace OwfCommit.V19RecordProofKit

open ClassicalInteraction V19MotionProof V19GaugeProof
open V19OpeningControlledGate (Word)
open V19SlotProofCompare (cost)
open V19SlotProofValid (live start size)
open V19SlotProofLayout (Recorded wires)
open V19SlotProofGate (budget)
open V19SlotProofBuild (joint)
open V19SlotProofNested (Tag both)
open V19SlotProofFinish (AcceptBit CoarseBits)
open V19RootRepairGate (localRead)
open V19FreshProofRead (RecordMatch)
open V19FreshProofSlot (good)
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

structure Kit (p j g n k : ℕ) where
  r : Fin n ↪ Fin j
  a : Fin g
  W : Word (p+j)
  A : Word (p+g)
  timeJ : budget W (wires p j) ≤ k
  timeE : budget A (wires p g) ≤ k
  freeJ : 2*(j+2) ≤ k
  freeE : 2*(g+2) ≤ k
  time : cost (n+1) ≤ k

variable {p j g n k d : ℕ} {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq Z]
  (T : Kit p j g n k) (code : Z ↪ Bits n) (decode : Bits n → Z)
  (J : Instrument X d) (E : Instrument Y d) (dim : 2^p = d)
  (read : Fin (localDim J) → Z) (accept : Y → Bool)

def Kit.components : Components Z (size p j g) k :=
  make (p := p) code decode T.r T.a T.W T.A T.timeJ T.timeE T.freeJ T.freeE T.time

def Certified : Prop :=
  ∃ (t : Tag J j) (u : Tag E g), Recorded J dim t T.W ∧ Recorded E dim u T.A ∧
    CoarseBits J t read code T.r ∧ AcceptBit J E u accept T.a

theorem Certified.valid (inverse : ∀ z, decode (code z) = z)
    (h : Certified T code J E dim read accept) :
    ∃ a b, Valid J (joint J E) read accept (start dim j g) a b (T.components code decode) := by
  obtain ⟨t,u,hj,he,values,verdict⟩ := h
  exact ⟨live J dim t g, both J E dim t u,
    make_valid J E dim t u read accept code decode T.r T.a T.W T.A
      hj he inverse values verdict T.timeJ T.timeE T.freeJ T.freeE T.time⟩

theorem repair {B : Type} [Fintype B] (J₀ J₁ : Instrument (Option B) d)
    (eqJ : Same J₀ J₁) (est : Unit → Instrument Y d) (eqE : Same E (est ()))
    (value : Y → ℝ) (tol : ℝ) (fuel : ℕ) (y : Y)
    (code : Option B ↪ Bits n) (decode : Bits n → Option B)
    (inverse : ∀ z, decode (code z) = z)
    (h : Certified T code J₀ E dim (localRead J₀ id) (good value tol y)) :
    RecordMatch J₁ est value tol fuel y (start dim j g)
      (recorded (T.components code decode) fuel) := by
  obtain ⟨a,b,ok⟩ := Certified.valid T code decode J₀ E dim _ _ inverse h
  exact V19SourceDeviceProof.transfer eqJ
    (V19FreshProofSlot.transfer J₀ E est value tol fuel y _ a b _ ok eqE)

end
end OwfCommit.V19RecordProofKit
