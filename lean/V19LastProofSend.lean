import V19LastProofLayer
import V19LastProofExact

/-! Generate the complete test, including the observer routines reading
a basis value from any larger indexed domain. -/
namespace OwfCommit.V19LastProofSend

open ClassicalInteraction
open V19StackProofCode (Word)
open V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofJoin V19RoutineProofMul
open V19RoutineProofFlush (fits_of_computes)
open V19RoutineProofPair (pack pair pack_len)
open V19RoutineProofScan (project prefixLen wrap)
open V19RoutineProofPredicate (natLt iteWord)
open V19CircuitProofPacket (cat)
open V19UniformWordMachine (Machine)
open V19DecodeProofList (Commands)
open V19HonestProofBits (len)
open V19GateStream (rawStep)
open V19DecodeProofWalk (Steps)
open V19ScheduleProofPlan (Plan pad pad_read bytes bytes_length)
open V19CoherentProofShape (Setup physical bits of_bits zeroes)
open V19BootProofScript (History)
open V19BootProofTape (Tape)
open V19CircuitProofTable (room lift source extended)
open V19RoutineProofSlice (take drop)
open V19RoutineProofTable (Given table)
open V19RoutineProofLoop (Range)
open V19RoutineProofSum (numEq)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 2300

open V19LastProofTicket (Ticket key scale Fields)
open V19LastProofPlan (Job Short Covers plan prep read arm short)
open V19LastProofLocal (Test)
open V19LastProofEmit (Writes)
open V19BootProofPanel (Shape Sized)
open V19CoherentProofStage (ComputesPlan)
open V19GateStream (encodeStep)
open V19RoutineProofSequence (serial count)
open V19DecodeProofLoad (gatesOf instructions)
open V19RoutineProofPredicate (natEq)
open V19RoutineProofRelease (literal)
open V19LastProofArm (Coord desc)
open V19LastProofFamily (Allocation shape sized zTest)
open V19BootProofPanel (header headCode)
open V19WireProofLayoutSizes (Sizes)
open V19LastProofDecode (coin results privateBits offset)
open V19LastProofTape (part_code read_code)
open V19LastProofPlan (setup)
open V19LastProofTicket (assemble)

variable {X : Type} {r p e t a k : X → ℕ} {u : X → Word}
    (A : ∀ i, Job (p i) (e i) (t i)) (D : Fields r u p e t)
    (W : Writes (scale r) (key u) (zTest A)) (B : Allocation A r u a k) (M : Machine)

local notation "S" => shape r u p a k t
local notation "head" => header S
local notation "R" => fun i => setup (p i) (a i) (k i) (t i) (head i)

def test (i : X) : Test (p i) := V19LastProofExact.test (A i) (B.covers i) (head i) M

include D B in
theorem sizes : Sizes r u R := by
  have Y := sized A D B
  exact ⟨Y.fit,Y.width,Y.slot,Y.steps,Y.coins,len D.input (headCode S Y)⟩

def pick (i : X) (v : Word) : Ticket e t :=
  ⟨i,coin (p i) (a i) (t i) (head i) v,results (p i) (a i) (e i) (k i) (t i) (head i) v⟩

include D W B in
theorem write : Writes r u (test A B M) := by
  let Z := sizes A D B
  have H := headCode S (sized A D B)
  obtain ⟨first,second⟩ := V19LastProofLayer.words (p := p) (a := a) (k := k)
    (t := t) (header := head) M Z D.steps H
  refine ⟨Z.physicalDigits M,first,second,?_⟩
  intro Y s v j F U J
  let z : Y → Ticket e t := fun y => pick (r := r) (u := u) (p := p) (e := e)
    (t := t) (k := k) (a := a) (s y) (desc (j y))
  have P := U.seq (Z.p.restrict s)
  have K := U.seq (Z.k.restrict s)
  have T := U.seq (D.steps.restrict s)
  have T' := U.seq (Z.t.restrict s)
  have E := U.seq (D.slot.restrict s)
  have L := U.seq (Z.header.restrict s)
  have D₁ := plus F (plus F (plus F P (number F 1)) L) (plus F T' (number F 1))
  have two := number F 2
  have data := assemble (u := u) z F U (part_code F two (drop F J D₁))
    (read_code F E K T (drop F J (plus F D₁ two)))
  have P₀ := V19LastProofEmit.leading
    (fun y => V19LastProofRotate.space ((R) (s y)) M) j F P J
  exact (V19LastProofFamily.extended A D W B).observe z
    (fun y => privateBits (p (s y)) (a (s y)) (desc (j y))) F data P₀

end
end OwfCommit.V19LastProofSend
