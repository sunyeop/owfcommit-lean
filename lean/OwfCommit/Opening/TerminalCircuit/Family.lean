import OwfCommit.Opening.TerminalCircuit.Ticket
import OwfCommit.Opening.TerminalCircuit.Emit
import OwfCommit.Arguments.Initialization.Controller

/-! Reserve one public width and one uniform instruction bound for every
terminal branch of each size, including histories of zero probability. -/
namespace OwfCommit.TerminalCircuitFamily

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

section Pad
variable {X : Type} {r p n : X → ℕ} {u : X → Word}

theorem padded (T : ∀ i, Test (p i)) (h : Fits r u) (N : Computes r u (digits n))
    (L : ∀ i, (T i).q ≤ n i) (W : Writes r u T) :
    Writes r u (fun i => TerminalCircuitPad.pad (T i) (L i)) := by
  refine ⟨N,TerminalCircuitEmit.lifted L (fun i => (T i).prepare) h W.width N W.prepare,
    TerminalCircuitEmit.lifted L (fun i => (T i).read) h W.width N W.read,?_⟩
  intro Y s w j F U J
  exact W.observe s (fun y => TerminalCircuitPack.read (T (s y)).q (j y)) F U
    (TerminalCircuitEmit.leading (fun y => L (s y)) j F (U.seq (W.width.restrict s)) J)

theorem steps (w : ∀ i, Steps (n i)) (h : Fits r u)
    (L : Commands r u (fun i => (w i).map rawStep)) : Poly r (fun i => (w i).length) :=
  size h (numEq (count h L) (fun _ => List.length_map _))

end Pad

variable {X : Type} {r p e t a k : X → ℕ} {u : X → Word} (A : ∀ i, Job (p i) (e i) (t i))

def Valid : Prop := ∀ i h W, (A i).calls.word h = some W →
    ArgumentImplementationPad.Correct W ∧ W.env ≤ e i ∧ W.gates.length ≤ e i

def Reads (r : X → ℕ) (u : X → Word) : Prop :=
  ∀ {Y : Type} (s : Y → X) {b : Y → ℕ} {v : Y → Word} (h : ∀ y, History (e (s y))),
    Fits b v → Poly b (fun y => r (s y)) → Computes b v (fun y => u (s y)) →
    Tape b v h → Commands b v (fun y => gatesOf ((A (s y)).calls.word (h y)))

abbrev zTest := TerminalCircuitTicket.test A

def shape (r : X → ℕ) (u : X → Word) (p a k t : X → ℕ) : Shape X where
  n := r
  u := u
  p i := p i+a i
  k := k
  t i := t i+2
  c _ := 2

structure Allocation (r : X → ℕ) (u : X → Word) (a k : X → ℕ) : Prop where
  space : Computes r u (digits a)
  slot : Computes r u (digits k)
  covers : ∀ i, Covers (A i) (a i) (k i)

variable (D : Fields r u p e t) (W : Writes (scale r) (key u) (zTest A))

include D W in
theorem reserve (V : Valid A) : ∃ a k, Allocation A r u a k := by
  obtain ⟨c,m,H⟩ := size D.fit W.width
  obtain ⟨d,b,F⟩ := (steps (fun z => (zTest A z).prepare) D.fit W.prepare).add
    (steps (fun z => (zTest A z).read) D.fit W.read)
  refine ⟨_,_,fuel D.input D.security c m,
    plus D.input D.slot (fuel D.input D.security d b),?_⟩
  intro i
  refine ⟨Nat.le_add_right ..,V i,?_,?_⟩
  · intro x h
    exact (H ⟨i,x,h⟩).trans (Nat.le_add_left ..)
  · intro x h
    have f : ((A i).test x h).prepare.length + ((A i).test x h).read.length ≤
        e i + d * (r i + 1)^b := (F ⟨i,x,h⟩).trans (Nat.le_add_left ..)
    exact ⟨(Nat.le_add_right ..).trans f,(Nat.le_add_left ..).trans f⟩

variable (B : Allocation A r u a k)

include D B in
theorem sized : Sized (shape r u p a k t) :=
  ⟨D.input,D.security,plus D.input D.width B.space,B.slot,
    plus D.input D.steps (number D.input 2),number D.input 2⟩

include D W B in
theorem extended :
    Writes (scale r) (key u) (fun z : Ticket e t =>
      arm (A z.i) (B.covers z.i) z.x z.h) :=
  padded (zTest A) D.fit
    (D.split.1.seq ((plus D.input D.width B.space).restrict Ticket.i))
    (fun z => (B.covers z.i).space z.x z.h) W

include D W B in
theorem callable (L : Reads A r u) :
    ProverInitializationController.Callable (shape r u p a k t) (fun i => plan (A i) (B.covers i)) := by
  intro Y s b v x h F R U J H _
  change ∀ y, Bits 2 at x
  change ∀ y, History (k (s y)) at h
  have P := U.compose (f := s) D.width R
  have E := U.compose (f := s) D.slot R
  have T := U.compose (f := s) D.steps R
  have Z := U.compose (f := s) B.space R
  have G := TerminalCircuitTape.change_width F E H
  have V := L s _ F R U G
  have C := TerminalCircuitShift.commands (fun y => (A (s y)).calls.word
    (TerminalCircuitPlan.compress (e (s y)) (h y))) F P Z V
  let z : Y → Ticket e t := fun y => ⟨s y,x y,short (e (s y)) (t (s y)) (h y)⟩
  have K := TerminalCircuitTicket.assemble (u := u) z F U J
    (TerminalCircuitTape.change_width F E (H.first F T))
  have code := extended A D W B
  have J₁ := K.compose (f := z) code.prepare R
  have J₂ := K.compose (f := z) code.read R
  refine ⟨?_,literal F [false]⟩
  apply (iteWord F (natLt F H.length T) C (iteWord F (natEq F H.length T) J₁ J₂)).output
  intro y
  dsimp only [plan]
  split
  · rfl
  · split
    · exact congrArg (serial encodeStep) (TerminalCircuitShift.direct_code _
        (prep (A (s y)) (B.covers (s y)) (x y) (z y).h)).symm
    · exact congrArg (serial encodeStep) (TerminalCircuitShift.direct_code _
        (read (A (s y)) (B.covers (s y)) (x y) (z y).h)).symm

include D W B in
theorem machine (L : Reads A r u) :
    ∃ M : Machine, ∀ i, ComputesPlan (ProverInitializationPanel.setup (shape r u p a k t) i) M
      (plan (A i) (B.covers i)) :=
  ProverInitializationController.controller _ _ (sized A D B) (callable A D W B L)

end
end OwfCommit.TerminalCircuitFamily
