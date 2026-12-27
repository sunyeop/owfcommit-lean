import OwfCommit.Opening.TerminalCircuit.Layer
import OwfCommit.Opening.TerminalCircuit.Exact

/-! Generate the complete test, including the observer routines reading
a basis value from any larger indexed domain. -/
namespace OwfCommit.TerminalCircuitSend

open ClassicalInteraction
open StackProgramCode (Word)
open StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin WordAlgorithmMul
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmPair (pack pair pack_len)
open WordAlgorithmScan (project prefixLen wrap)
open WordAlgorithmPredicate (natLt iteWord)
open GateArithmeticPacket (cat)
open UniformWordMachine (Machine)
open VerifierInputList (Commands)
open HonestImplementationBits (len)
open GateStream (rawStep)
open VerifierInputWalk (Steps)
open RoundSchedulePlan (Plan pad pad_read bytes bytes_length)
open CoherentSimulationShape (Setup physical bits of_bits zeroes)
open ProverInitializationScript (History)
open ProverInitializationTape (Tape)
open GateArithmeticTable (room lift source extended)
open WordAlgorithmSlice (take drop)
open WordAlgorithmTable (Given table)
open WordAlgorithmLoop (Range)
open WordAlgorithmSum (numEq)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 2300

open TerminalCircuitTicket (Ticket key scale Fields)
open TerminalCircuitPlan (Job Short Covers plan prep read arm short)
open TerminalCircuitLocal (Test)
open TerminalCircuitEmit (Writes)
open ProverInitializationPanel (Shape Sized)
open CoherentSimulationStage (ComputesPlan)
open GateStream (encodeStep)
open WordAlgorithmSequence (serial count)
open VerifierInputLoad (gatesOf instructions)
open WordAlgorithmPredicate (natEq)
open WordAlgorithmRelease (literal)
open TerminalCircuitArm (Coord desc)
open TerminalCircuitFamily (Allocation shape sized zTest)
open ProverInitializationPanel (header headCode)
open CircuitWiringLayoutSizes (Sizes)
open TerminalCircuitDecode (coin results privateBits offset)
open TerminalCircuitTape (part_code read_code)
open TerminalCircuitPlan (setup)
open TerminalCircuitTicket (assemble)

variable {X : Type} {r p e t a k : X → ℕ} {u : X → Word}
    (A : ∀ i, Job (p i) (e i) (t i)) (D : Fields r u p e t)
    (W : Writes (scale r) (key u) (zTest A)) (B : Allocation A r u a k) (M : Machine)

local notation "S" => shape r u p a k t
local notation "head" => header S
local notation "R" => fun i => setup (p i) (a i) (k i) (t i) (head i)

def test (i : X) : Test (p i) := TerminalCircuitExact.test (A i) (B.covers i) (head i) M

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
  obtain ⟨first,second⟩ := TerminalCircuitLayer.words (p := p) (a := a) (k := k)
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
  have P₀ := TerminalCircuitEmit.leading
    (fun y => TerminalCircuitRotate.space ((R) (s y)) M) j F P J
  exact (TerminalCircuitFamily.extended A D W B).observe z
    (fun y => privateBits (p (s y)) (a (s y)) (desc (j y))) F data P₀

end
end OwfCommit.TerminalCircuitSend
