import V19HonestProofLookup
import V19HonestProofImage
import V19HonestProofPrograms

/-! Finite polynomial programs for the five primitives of the scheduled protocol on arbitrary wire data. -/
namespace OwfCommit.V19HonestProofPrimitives

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19FairTapeMachine (WidthCode WidthProgram)
open V19CircuitProofTable (room lift index source extended)
open V19RoutineProofSum (logTwo numEq testLt modulo)
open V19CircuitProofPacket (cat)
open TwoPhaseCommitment InteractiveHashing HonestOpening
open V19HonestProofBits
open V19RoutineProofVector (eqWord)
open V19RoutineProofPredicate
open V19HashProofValid (sized of_sized)
open GraphWire (readUnary takeExact parseFrame frame)
open V19RoutineProofEqual (words)
open V19RoutineProofFrame
open V19RoutineProofScan (skip past scan wrap field)
open GraphWire (encodeVector parseVector)
open V19RoutineProofFields
open V19RoutineProofTrace (record body item)
open V19RoutineProofHistory (History sizeOfTrace content make headPart tailPart singleton concat)
open V19HonestProofToeplitz (asBits view)
open V19RoutineProofFold (fold)
open V19PublicKey V19IndexedWireHash
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.V19Grid.lengthCode OwfCommit.V19Grid.fallbackPrimitives from V19Grid

variable {X : Type} {r n k : X → ℕ} {u v w : X → Word} {t : X → Transcript}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}

local notation "A" => V19Grid.schedule I.wire f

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
    Checks r u (fun x => V19Parameters.output (n x) 0 < n x) :=
  natLt input (V19HonestProofCompute.out input N (number input 0)) N

theorem build (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (input : Fits r u) (N : Computes r u (digits n)) :
    Ops r u (fun x => (A).primitives (n x)) := by
  have test := gate input N
  constructor
  · intro v V
    have y := V19HonestProofImage.from_owf hf W input N V
    apply (iteWord input test y (literal input [])).output
    intro x
    by_cases h : V19Parameters.output (n x) 0 < n x <;>
      simp only [V19Grid.schedule,OwfCommit.V19Grid.lengthCode,h,ite_true,ite_false,
        dite_true,dite_false] <;> rfl
  · intro k v w K V B
    have y := V19HonestProofToeplitz.node input V B K
    apply (iteWord input test y (literal input [])).output
    intro x
    by_cases h : V19Parameters.output (n x) 0 < n x <;>
      simp only [V19Grid.schedule,OwfCommit.V19Grid.lengthCode,h,ite_true,ite_false,
        dite_true,dite_false] <;> rfl
  · intro t v T V
    have y := V19HonestProofLookup.lookup input T V
    apply (iteWord input test y V).output
    intro x
    by_cases h : V19Parameters.output (n x) 0 < n x <;>
      simp only [V19Grid.schedule,OwfCommit.V19Grid.lengthCode,h,ite_true,ite_false,
        dite_true,dite_false] <;> rfl
  · intro v w V B
    exact (V19HashProofValid.evaluate C input N V B).output (fun x => by rw [V19Grid.targetWire])
  · intro v w V B
    exact (V19HonestProofToeplitz.mask input V B).output (fun x => by rw [V19Grid.maskWire])

theorem label {H : X → Primitives} (input : Fits r u) (O : Ops r u H)
    {p : X → NodeRecord} (T : History r u (fun x => (p x).transcript))
    (J : Computes r u (fun x => (p x).index)) (S : Computes r u (fun x => (p x).seed))
    (K : Computes r u (digits fun x => (p x).hashLength)) (V : Computes r u v) :
    Computes r u (fun x => [labelMatches (H x) (p x) (v x)]) := by
  apply (words input (O.ih T J) (cat input S (O.node K S V))).output
  intro x
  exact congrArg (fun b => [b]) (Bool.eq_iff_iff.mpr (by simp [labelMatches]))

end OwfCommit.V19HonestProofPrimitives
