import OwfCommit.Arguments.Implementation.Marker
import OwfCommit.Arguments.Implementation.Fork
import OwfCommit.Opening.TerminalCircuit.Row

/-! Generate the coherent, recorded and rejected opening arms from their native row and coin. -/
namespace OwfCommit.ArgumentImplementationArms

open ClassicalInteraction
open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmFlush WordAlgorithmGrowth WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticPacket (cat)
open UniformWordMachine (Machine Result)
open HonestImplementationBits (len)
open WordAlgorithmSum (numEq)
open NPRowCodec (encodeNat encodeTranscript)
open RoundInputCodeBinary (encoded number_of_repr)
open WordAlgorithmScan (wrap project scan)
open GraphWire (frame encodeVector)
open GateArithmeticTable (room lift)
open WordAlgorithmSequence (serial Data)
open WordAlgorithmTrace (record)
open FiniteGateSet
open GateStream (rawStep encodeStep)
open VerifierInputWalk (Steps)
open VerifierInputList (Commands)
open WordAlgorithmList (concatenate)
open OpeningNativeControl (enableWire scratchWire dataWire)
open WordAlgorithmPredicate (Checks natEq natLt iteWord branch transfer)
open WordAlgorithmEqual (words)
open HonestImplementationBits (both neg)
open HonestImplementationCases (Bit)
open TerminalCircuitArm (Coord desc)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

open ArgumentReduction GraphInteraction HamiltonianProtocol ProverInstruments
open SharedOpeningProgram (Hardware Query Program adaptive adaptivePhysical guarded)
open OpeningCommonLayoutCore (adaptiveAnswers adaptiveFit adaptiveEnv rotationWord)
open OpeningCommonLayout (width)
open ProverInitializationRow (Public)
open GraphAccessBasic (Traces)
open VerifierInputLoad (instructions)
open VerifierInputReport (save)

variable {X : Type} {r n p j m : X → ℕ} {u x c : X → Word} {G : X → GraphInstance}
    {t : ∀ i, Commitments (G i).vertices} {R : Relation} (A : Program R)

local notation "response[" i "]" => adaptiveAnswers A (n i) (p i) (x i) (G i) (j i) (t i) (c i)
local notation "fit[" i "]" => adaptiveFit A (n i) (p i) (x i) (G i) (j i) (t i) (c i)
local notation "size[" i "]" => adaptiveEnv A (n i) (p i) (x i) (G i) (j i) (t i) (c i)
local notation "wires[" i "]" => width (p i) (size[i])
local notation "go[" i "]" => OpeningCommonLayout.word (response[i]) (fit[i])
local notation "changeBasis[" i "]" => rotationWord A (n i) (p i) (x i) (G i) (j i) (t i) (c i)
local notation "dataAt[" i "]" => OpeningTerminalDecode.word A (n i) (p i) (x i) (G i) (j i) (t i) (c i)
local notation "layoutAt[" i "]" => OpeningTerminalDecode.layout A (n i) (p i) (x i) (G i) (j i) (t i) (c i) (m i)

open ArgumentImplementationMotor (Ready)
open ArgumentImplementationAddress (message flag)
open ArgumentImplementationSlot (slot)
open GraphAccessBasic (pos)
open EdgeDephasing (Labels FullBasis)
open ResponseMeasurement (Layout)
open private OwfCommit.NPLocalOpening.decodeFull from OwfCommit.Arguments.Provers.LocalOpening
local notation "decoded" => OwfCommit.NPLocalOpening.decodeFull
variable {s : ∀ i, Fin (m i)} {e : ∀ i, Edge (G i).vertices}
local notation "L[" i "]" => layoutAt[i] false
local notation "fullAt[" i "]" => (L[i]).full.labels


open TerminalCircuitUniform (Generated)
open TerminalCircuitArm (Arm)
open TerminalCircuitCases (coherent recorded selected)
open ArgumentImplementationMotor (width_code run rotation)
open ArgumentImplementationMarker (mark vector presence full_label alternate accept accept_slot)
open ArgumentImplementationFork (relabel)

open PublicHashKey IndexedWireHash
open FairTapeMachine (WidthCode)

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d)

local notation "P" => PublicTheorem.protocol I.wire f

local notation "co[" i "]" => coherent A P (n i) (p i) (x i) (G i) (j i) (t i) (c i) (s i)
local notation "recAt[" i "]" => recorded A P (n i) (p i) (x i) (G i) (j i) (t i) (c i) (s i) (e i)

include hf C W


theorem first (a : Ready r u n p x G j t c)
    (S : Computes r u (digits fun i => (s i).val))
    (hit : ∀ i, (edgeOrder (G i).vertices)[(s i).val]? = some (e i)) :
    Generated r u (fun i => co[i]) := by
  refine ⟨width_code A a,number a.input 0,plus a.input S (number a.input 1),
    run A a false,ArgumentImplementationFork.empty a.input,rotation A a,?_,?_,?_⟩
  · intro Y σ w k h U J
    have a' := a.pull σ h U
    have S' := U.seq (S.restrict σ)
    have L := flag (m := m ∘ σ) A hf C W a' false (k := k) J
    have D := presence (s := fun i => s (σ i)) (e := fun i => e (σ i)) A a'
      k (fun i => hit (σ i))
    have Z := vector (m := m ∘ σ) A a' (k := k) J S' (fun i => (s (σ i)).isLt.le)
    exact mark h (both h L D) Z
  · intro Y σ w k h U J
    exact full_label (s := fun i => s (σ i)) (e := fun i => e (σ i)) A
      (a.pull σ h U) (k := k) J (U.seq (S.restrict σ)) (fun i => hit (σ i))
  · intro Y σ w k z h U J Z
    have L := flag (m := m ∘ σ) A hf C W (a.pull σ h U) true (k := k) J
    exact accept (m := fun i => (s (σ i)).val) (z := z) h Z L


theorem second (a : Ready r u n p x G j t c)
    (M : Computes r u (digits m)) (S : Computes r u (digits fun i => (s i).val))
    (hit : ∀ i, (edgeOrder (G i).vertices)[(s i).val]? = some (e i)) :
    Generated r u (fun i => recAt[i]) := by
  have Q := width_code A a
  have Z := ArgumentImplementationRail.rail (w := fun i => changeBasis[i]) a.input Q (rotation A a)
  refine ⟨Q,number a.input 2,plus a.input M (number a.input 1),run A a false,Z.1,Z.2,?_,?_,?_⟩
  · intro Y σ w k h U J
    have a' := a.pull σ h U
    have L := flag (m := m ∘ σ) A hf C W a' false (k := k) J
    have D := vector (m := m ∘ σ) A a' (k := k) J (U.seq (M.restrict σ)) (fun _ => le_rfl)
    exact mark h L D
  · intro Y σ w k h U J
    have D := (ArgumentImplementationRail.coordinates (i := k) h (U.seq (Q.restrict σ)) J).1
    exact alternate (s := fun i => s (σ i)) (e := fun i => e (σ i)) A P (a.pull σ h U)
      (k := fun i => TerminalCircuitRail.forget (k i)) D (U.seq (S.restrict σ)) (fun i => hit (σ i))
  · intro Y σ w k z h U J Z
    have D := (ArgumentImplementationRail.coordinates (i := k) h (U.seq (Q.restrict σ)) J).2
    exact accept_slot (m := m ∘ σ) (z := z) (s := fun i => s (σ i))
      h Z (U.seq (S.restrict σ)) D

omit hf C W in
theorem dead (input : Fits r u) (D : Computes r u (digits p)) :
    Generated r u (fun i => TerminalCircuitRow.dead (p i)) := by
  have K := ArgumentImplementationFork.empty input
  refine ⟨D,number input 0,number input 0,K,K,K,?_,?_,?_⟩
  · intro Y σ w k h U J
    exact literal h []
  · intro Y σ w k h U J
    exact literal h []
  · intro Y σ w k z h U J Z
    exact literal h [false]

theorem choose {coin : X → Bits 2} (input : Fits r u) (row : Public r u n x G j)
    (D : Computes r u (digits p)) (T : Traces r u t) (Ctrl : Computes r u c)
    (M : Computes r u (digits m)) (S : Computes r u (digits fun i => (s i).val))
    (B : Computes r u (fun i => List.ofFn (coin i)))
    (hit : ∀ i, (edgeOrder (G i).vertices)[(s i).val]? = some (e i)) :
    Generated r u (fun i => selected A P (n i) (p i) (x i) (G i) (j i) (t i) (c i)
      (s i) (e i) (coin i)) := by
  have test : Checks r u (fun i => coin i = fun _ => false) :=
    transfer (words input B (literal input (List.ofFn (fun _ : Fin 2 => false))))
      (fun _ => List.ofFn_injective.eq_iff)
  have a : Ready r u n p x G j t c := ⟨input,row,D,T,Ctrl⟩
  apply ArgumentImplementationFork.split input test
  · let σ : {i // coin i = fun _ => false} → X := Subtype.val
    have a' := a.pull σ (input.restrict σ) (identity _ _)
    apply relabel (first (s := fun i => s (σ i)) (e := fun i => e (σ i))
      A hf C W a' (S.restrict σ) (fun i => hit (σ i)))
    intro i
    exact (ite_eq_left i.property).symm
  · let σ : {i // ¬ coin i = fun _ => false} → X := Subtype.val
    have a' := a.pull σ (input.restrict σ) (identity _ _)
    apply relabel (second (s := fun i => s (σ i)) (e := fun i => e (σ i))
      A hf C W a' (M.restrict σ) (S.restrict σ) (fun i => hit (σ i)))
    intro i
    exact (ite_eq_right i.property).symm

end
end OwfCommit.ArgumentImplementationArms
