import OwfCommit.Protocol.HonestImplementation.Lookup
import OwfCommit.Protocol.HonestImplementation.Image
import OwfCommit.Protocol.HonestImplementation.Programs

/-! Finite polynomial programs for the five primitives of the scheduled protocol on arbitrary wire data. -/
namespace OwfCommit.HonestImplementationPrimitives

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open FairTapeMachine (WidthCode WidthProgram)
open GateArithmeticTable (room lift index source extended)
open WordAlgorithmSum (logTwo numEq testLt modulo)
open GateArithmeticPacket (cat)
open TwoPhaseCommitment InteractiveHashing HonestOpening
open HonestImplementationBits
open WordAlgorithmVector (eqWord)
open WordAlgorithmPredicate
open IndexedHashCircuitValid (sized of_sized)
open GraphWire (readUnary takeExact parseFrame frame)
open WordAlgorithmEqual (words)
open WordAlgorithmFrame
open WordAlgorithmScan (skip past scan wrap field)
open GraphWire (encodeVector parseVector)
open WordAlgorithmFields
open WordAlgorithmTrace (record body item)
open WordAlgorithmHistory (History sizeOfTrace content make headPart tailPart singleton concat)
open HonestImplementationToeplitz (asBits view)
open WordAlgorithmFold (fold)
open PublicHashKey IndexedWireHash
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.ProtocolGrid.lengthCode OwfCommit.ProtocolGrid.fallbackPrimitives from OwfCommit.Trees.ProtocolGrid

variable {X : Type} {r n k : X → ℕ} {u v w : X → Word} {t : X → Transcript}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}

local notation "A" => ProtocolGrid.schedule I.wire f

structure Ops (r : X → ℕ) (u : X → Word) (H : X → Primitives) : Prop where
  image : ∀ {v}, Computes r u v → Computes r u (fun x => (H x).image (v x))
  node : ∀ {k v w}, Computes r u (digits k) → Computes r u v → Computes r u w →
    Computes r u (fun x => (H x).nodeHash (k x) (v x) (w x))
  ih : ∀ {t v}, History r u t → Computes r u v →
    Computes r u (fun x => (H x).ihLabel (t x) (v x))
  target : ∀ {v w}, Computes r u v → Computes r u w →
    Computes r u (fun x => (H x).targetHash (v x) (w x))
  bit : ∀ {v w}, Computes r u v → Computes r u w →
    Computes r u (fun x => [(H x).bitHash (v x) (w x)])

theorem gate (input : Fits r u) (N : Computes r u (digits n)) :
    Checks r u (fun x => ThresholdParameters.output (n x) 0 < n x) :=
  natLt input (HonestImplementationCompute.out input N (number input 0)) N

theorem build (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (input : Fits r u) (N : Computes r u (digits n)) :
    Ops r u (fun x => (A).primitives (n x)) := by
  have test := gate input N
  constructor
  · intro v V
    have y := HonestImplementationImage.from_owf hf W input N V
    apply (iteWord input test y (literal input [])).output
    intro x
    by_cases h : ThresholdParameters.output (n x) 0 < n x <;>
      simp only [ProtocolGrid.schedule,OwfCommit.ProtocolGrid.lengthCode,h,ite_true,ite_false,
        dite_true,dite_false] <;> rfl
  · intro k v w K V B
    have y := HonestImplementationToeplitz.node input V B K
    apply (iteWord input test y (literal input [])).output
    intro x
    by_cases h : ThresholdParameters.output (n x) 0 < n x <;>
      simp only [ProtocolGrid.schedule,OwfCommit.ProtocolGrid.lengthCode,h,ite_true,ite_false,
        dite_true,dite_false] <;> rfl
  · intro t v T V
    have y := HonestImplementationLookup.lookup input T V
    apply (iteWord input test y V).output
    intro x
    by_cases h : ThresholdParameters.output (n x) 0 < n x <;>
      simp only [ProtocolGrid.schedule,OwfCommit.ProtocolGrid.lengthCode,h,ite_true,ite_false,
        dite_true,dite_false] <;> rfl
  · intro v w V B
    exact (IndexedHashCircuitValid.evaluate C input N V B).output (fun x => by rw [ProtocolGrid.targetWire])
  · intro v w V B
    exact (HonestImplementationToeplitz.mask input V B).output (fun x => by rw [ProtocolGrid.maskWire])

theorem label {H : X → Primitives} (input : Fits r u) (O : Ops r u H)
    {p : X → NodeRecord} (T : History r u (fun x => (p x).transcript))
    (J : Computes r u (fun x => (p x).index)) (S : Computes r u (fun x => (p x).seed))
    (K : Computes r u (digits fun x => (p x).hashLength)) (V : Computes r u v) :
    Computes r u (fun x => [labelMatches (H x) (p x) (v x)]) := by
  apply (words input (O.ih T J) (cat input S (O.node K S V))).output
  intro x
  exact congrArg (fun b => [b]) (Bool.eq_iff_iff.mpr (by simp [labelMatches]))

end OwfCommit.HonestImplementationPrimitives
