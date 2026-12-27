import OwfCommit.Hashing.TargetReduction.Retag
import OwfCommit.Hashing.TargetReduction.Wires
import OwfCommit.Hashing.TargetReduction.Transport
import OwfCommit.Recording.ResponseSampler.Mix

/-! Classical data at the key cut. Reading the slot, forming the public challenge, and replacing the selected key all use one and the same measured candidate. A missing slot retains its explicit false flag. -/
namespace OwfCommit.TargetReductionContinued

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmHistory (History)
open HonestImplementationCases (Bit)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open PublicHashKey (Index)
open LengthNormalization (Secure)
open TargetReductionSchedule (Num BitCode)
open ResponseSamplerMix (Feed)
open ResponseSamplerLaw (input)
open RecorderControllerCodec (Table encode cell)
open KeyInjection (Tape send inject layout)
open FairTapeMachine (append append_cells)
open GateArithmeticPacket (cat)
open NormalizationInput (Uniform split_append)
open TwoPhaseCommitment (splitTape)
open TargetReductionTransport (Routine)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
set_option maxRecDepth 2300
attribute [local irreducible] ProtocolGrid.schedule ExchangeGrammar.rule

variable {X : Type} {r n p q : X → ℕ} {u : X → Word} {v : ℕ → ℕ}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} (f : FunctionFamily d)
    (C : Code I) (W : WidthCode d) {feed : Feed I v}

local notation "S" => ProtocolGrid.schedule I.wire f

variable {arg : ∀ x, Bits (v (n x))} {y : ∀ x, Bits (F.width (n x))}
    {L : ∀ x, Table ((ProtocolGrid.schedule I.wire f).copies.count (n x)) (p x) (F.width (n x))}
    {i : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).copies.count (n x))}
    {l : ∀ x, Fin (q x)}
    {tape : ∀ x, Tape (ProtocolGrid.schedule I.wire f) (n x)}

theorem supplied
    (ok : Routine (a := v) (b := F.width) (v := input I) feed)
    (h : Fits r u) (N : Num r u n) (B : BitCode r u arg) (Y : BitCode r u y) :
    BitCode r u (fun x => feed (n x) (arg x) (y x)) := by
  let packet := fun x => append (arg x) (y x)
  have Z : BitCode r u packet := (cat h B Y).output (fun _ => (append_cells ..).symm)
  apply (ok (y := packet) h N Z).output
  intro x
  simp only [packet,split_append]

include C W

theorem continued
    (ok : Routine (a := v) (b := F.width) (v := input I) feed)
    (hw : ∀ x, p x = q x) (h : Fits r u) (N : Num r u n)
    (P : Num r u p) (E : Computes r u (fun x => encode (L x)))
    (J : Num r u (fun x => (i x).val)) (K : Num r u (fun x => (l x).val))
    (B : BitCode r u arg) (T : BitCode r u tape) :
    let a := fun x => L x (i x) (Fin.cast (hw x).symm (l x))
    let payload := fun x => (a x).getD (fun _ => false)
    let bits := fun x => feed (n x) (arg x) (payload x)
    let key := fun x => send I f (n x) (I.wire.read (n x) (bits x))
    let patched := fun x => inject S (n x) (i x) (key x) (layout S (n x) (i x) (tape x)).2
    Bit r u (fun x => (a x).isSome) ∧ BitCode r u payload ∧
    BitCode r u bits ∧ BitCode r u key ∧ BitCode r u patched := by
  obtain ⟨_,D,_⟩ := IndexedHashCircuitEval.widths C h N
  obtain ⟨flag,Y⟩ := TargetReductionRetag.read (L := L) (i := i) (j := l) hw h P D E J K
  have V := supplied (I := I) (feed := feed) (arg := arg) ok h N B Y
  have A := TargetReductionWires.send (I := I) f (n := n) V
  have R := TargetReductionWires.inject f C W (i := i) (tape := tape) h N J A T
  exact ⟨flag,Y,V,A,R⟩

end
end OwfCommit.TargetReductionContinued
