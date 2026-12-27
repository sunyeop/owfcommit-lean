import OwfCommit.Arguments.Initialization.Packet

/-! Rules for concatenation and padding of uniform measured programs. -/
namespace OwfCommit.ProverInitializationBind

open ClassicalInteraction HamiltonianProtocol MatrixGuess ArgumentReduction
open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticTable (room lift source extended)
open WordAlgorithmSum (numEq)
open GateArithmeticPacket (cat)
open WordAlgorithmPredicate (Checks branch natEq natLt iteWord transfer)
open WordAlgorithmScan (wrap project prefixLen)
open WordAlgorithmTrace (record)
open WordAlgorithmSequence (Data serial)
open HonestImplementationCases (Bit byTest casesOf defaultCase)
open HonestImplementationBits (len)
open ProverInitializationScript (History Script readout)
open RoundSchedulePlan (bytes bytes_length)
open VerifierInputList (Commands)
open VerifierInputLoad (instructions gatesOf)
open FiniteGateSet (basis)
open SharedOpeningProgram (Hardware Query Program adaptivePhysical guarded sourcePhysical)
open SenderMachine (memory width)
open GraphWire (frame)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false

open ProverInitializationTape (Tape)
open ProverInitializationRepeat (Info)
open ProverInitializationPacket (packValue Present)

variable {X : Type} {r d k m : X → ℕ} {u : X → Word}
    {Y Z : X → Type} {e : ∀ x, Y x → Word} {b : ∀ x, Z x → Word}
    {A : ∀ x, Script (d x) (k x) (Y x)} {B : ∀ x, Y x → Script (d x) (k x) (Z x)}
    {h : ∀ x, History (k x)}

theorem bind (input : Fits r u) (M : Computes r u (digits m)) (H : Tape r u h)
    (S : Info r u e A h)
    (T : Info r u b (fun x => B x ((A x).value ((h x).take (m x))))
      (fun x => (h x).drop (m x))) :
    Info r u b (fun x => (A x).bind (m x) (B x)) h := by
  refine ⟨?_,T.value⟩
  apply (iteWord input (natLt input H.length M) S.gates T.gates).output
  intro x
  dsimp only [Script.bind]
  split <;> rfl

theorem limit (input : Fits r u) (M : Computes r u (digits m)) (H : Tape r u h)
    (S : Info r u e A h) (T : Info r u e A (fun x => (h x).take (m x))) :
    Info r u e (fun x => (A x).limit (m x)) h := by
  refine ⟨?_,T.value⟩
  apply (iteWord input (natLt input H.length M) S.gates (literal input [false])).output
  intro x
  dsimp only [Script.limit]
  split <;> rfl

theorem restrict (S : Info r u e A h) {T : Type} (p : T → X) :
    Info (fun i => r (p i)) (fun i => u (p i)) (fun i => e (p i)) (fun i => A (p i))
      (fun i => h (p i)) := ⟨S.gates.restrict p,S.value.restrict p⟩

theorem byTest {v : X → Bool} (input : Fits r u) (V : Bit r u v)
    (yes : ∀ {T : Type} (p : T → X), (∀ i, v (p i) = true) →
      Info (fun i => r (p i)) (fun i => u (p i)) (fun i => e (p i)) (fun i => A (p i))
        (fun i => h (p i)))
    (no : ∀ {T : Type} (p : T → X), (∀ i, v (p i) = false) →
      Info (fun i => r (p i)) (fun i => u (p i)) (fun i => e (p i)) (fun i => A (p i))
        (fun i => h (p i))) : Info r u e A h :=
  ⟨HonestImplementationCases.byTest input V (fun p eq => (yes p eq).gates) (fun p eq => (no p eq).gates),
    HonestImplementationCases.byTest input V (fun p eq => (yes p eq).value) (fun p eq => (no p eq).value)⟩

theorem casesInfo {o : ∀ x, Option (Z x)} (input : Fits r u)
    (V : HonestImplementationCases.Some r u o)
    (yes : ∀ {T : Type} (p : T → X) (a : ∀ i, Z (p i)), (∀ i, o (p i) = some (a i)) →
      Info (fun i => r (p i)) (fun i => u (p i)) (fun i => e (p i)) (fun i => A (p i))
        (fun i => h (p i)))
    (no : ∀ {T : Type} (p : T → X), (∀ i, o (p i) = none) →
      Info (fun i => r (p i)) (fun i => u (p i)) (fun i => e (p i)) (fun i => A (p i))
        (fun i => h (p i))) : Info r u e A h :=
  ⟨casesOf (o := o) input V (fun p a eq => (yes p a eq).gates) (fun p eq => (no p eq).gates),
    casesOf (o := o) input V (fun p a eq => (yes p a eq).value) (fun p eq => (no p eq).value)⟩

end
end OwfCommit.ProverInitializationBind
