import OwfCommit.Arguments.Initialization.Repeat
import OwfCommit.Arguments.Initialization.Access
import OwfCommit.Arguments.Initialization.Row

/-! Case analysis on an optional report whose message payload may itself
be a state with an input-dependent type. The empty word denotes abort. -/
namespace OwfCommit.ProverInitializationPacket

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
open VerifierInputReport (save)

variable {X : Type} {r d k : X → ℕ} {u v : X → Word}
    {Y : X → Type} {Z : X → Type} {e : ∀ x, Y x → Word}
    {o : ∀ x, Option (Y x × Word)} {h : ∀ x, History (k x)}

def packValue {B : Type} (e : B → Word) : Option (B × Word) → Word
  | none => []
  | some (v,c) => frame (e v) ++ c

abbrev Present (r : X → ℕ) (u : X → Word) {Y : X → Type} (e : ∀ x, Y x → Word)
    (o : ∀ x, Option (Y x × Word)) :=
  Computes r u (fun x => packValue (e x) (o x))

theorem present (input : Fits r u) (R : Present r u e o) :
    Bit r u (fun x => (o x).isSome) := by
  apply (WordAlgorithmScan.read input R).2.2.output
  intro x
  dsimp only
  rcases o x with _ | ⟨v,c⟩
  · rfl
  · simp [packValue]

theorem split {vResult : X → Word} (input : Fits r u) (R : Present r u e o)
    (live : ∀ {B : Type} (p : B → X) (v : ∀ i, Y (p i)) (c : B → Word),
      (∀ i, o (p i) = some (v i,c i)) →
      Computes (fun i => r (p i)) (fun i => u (p i)) (fun i => e (p i) (v i)) →
      Computes (fun i => r (p i)) (fun i => u (p i)) c →
      Computes (fun i => r (p i)) (fun i => u (p i)) (fun i => vResult (p i)))
    (dead : ∀ {B : Type} (p : B → X), (∀ i, o (p i) = none) →
      Computes (fun i => r (p i)) (fun i => u (p i)) (fun i => vResult (p i))) :
    Computes r u vResult := by
  apply casesOf (o := o) input (present input R) _ dead
  intro B p a eq
  obtain ⟨T,C⟩ := project (v := fun i => e (p i) (a i).1) (w := fun i => (a i).2)
    (input.restrict p) ((R.restrict p).output (by intro i; rw [eq i]; rfl))
  exact live p _ _ eq T C

theorem save_pack (o : Option (Word × Word)) : save o = packValue id o := by
  cases o <;> rfl

theorem saved {o : X → Option (Word × Word)} (O : Computes r u (fun x => save (o x))) :
    Present r u (fun _ => id) o := O.output (fun _ => save_pack _)

variable {S : ∀ x, Script (d x) (k x) (Z x)} {b : ∀ x, Z x → Word}

theorem splitInfo (input : Fits r u) (R : Present r u e o)
    (live : ∀ {B : Type} (p : B → X) (v : ∀ i, Y (p i)) (c : B → Word),
      (∀ i, o (p i) = some (v i,c i)) →
      Computes (fun i => r (p i)) (fun i => u (p i)) (fun i => e (p i) (v i)) →
      Computes (fun i => r (p i)) (fun i => u (p i)) c →
      Info (fun i => r (p i)) (fun i => u (p i)) (fun i => b (p i)) (fun i => S (p i))
        (fun i => h (p i)))
    (dead : ∀ {B : Type} (p : B → X), (∀ i, o (p i) = none) →
      Info (fun i => r (p i)) (fun i => u (p i)) (fun i => b (p i)) (fun i => S (p i))
        (fun i => h (p i))) : Info r u b S h := by
  have out : Computes r u (fun x => frame (serial GateStream.encodeStep (gatesOf ((S x).word (h x)))) ++
      b x ((S x).value (h x))) := by
    apply split input R
    · intro B p v c eq V C
      have info := live p v c eq V C
      exact cat (input.restrict p) (wrap (input.restrict p) info.gates) info.value
    · intro B p eq
      have info := dead p eq
      exact cat (input.restrict p) (wrap (input.restrict p) info.gates) info.value
  have both := project input out
  exact ⟨both.1,both.2⟩

theorem transport {S' : ∀ x, Script (d x) (k x) (Z x)} (I : Info r u b S h)
    (eq : ∀ x, S x = S' x) : Info r u b S' h := by
  rw [← funext eq]
  exact I

theorem noneInfo {e : ∀ x, Y x → Word} (input : Fits r u) :
    Info r u (fun x => packValue (e x))
      (fun x => Script.pure (d := d x) (none : Option (Y x × Word))) h :=
  ⟨literal input [false],literal input []⟩

end
end OwfCommit.ProverInitializationPacket
