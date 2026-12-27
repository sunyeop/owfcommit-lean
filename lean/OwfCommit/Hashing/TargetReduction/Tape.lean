import OwfCommit.Hashing.TargetReduction.Route
import OwfCommit.Hashing.TargetReduction.Transport
import OwfCommit.Recording.ResponseSampler.Select

/-! A public tape for the reduction comprises the length-preserving image, the random target, the padded selector and the unmodified public key. Padding may reuse the first choice, since the comparison counts zero success on such tapes. -/
namespace OwfCommit.TargetReductionTape

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticTable (room lift index source extended)
open GateArithmeticPacket (cat)
open LengthPreservingHashEndpoint (Instance)
open HonestImplementationBits (dot width)
open TargetReductionLinear (MatrixKey linear affine)
open TargetReductionProduct (Blocks Keys digest)
open TwoPhaseCommitment (splitTape)
open TargetReductionMatrix
open TargetReductionPacket (block guesses depth publicKey keyWidth family input Choice selector cases)
open TargetReductionWidths
open WordAlgorithmWidth (invoke)
open NormalizationInput (Transform Uniform pieces split_append)
open FairTapeMachine (append WidthCode)
open TargetReductionTransport (Function2 Routine)
open PermutationDecoder (binary)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable (L : Instance)

abbrev data (n : ℕ) := input (L.v n) n
abbrev positions (n : ℕ) := cases (L.v n) n
abbrev coins (n : ℕ) := Nat.clog 2 (positions L n)
abbrev keys (n : ℕ) := keyWidth (L.v n) n
abbrev query (n : ℕ) := keys L n + data L n
abbrev first (n : ℕ) := L.v n + data L n
abbrev second (n : ℕ) := first L n + coins L n
abbrev tape (n : ℕ) := second L n + keys L n

def firstCode : WidthCode (first L) :=
  TargetReductionArithmetic.add L.program (inputCode L.program)

def secondCode : WidthCode (second L) :=
  TargetReductionArithmetic.add (firstCode L) (choiceCode L.program)

def tapeCode : WidthCode (tape L) :=
  TargetReductionArithmetic.add (secondCode L) (keyCode L.program)

theorem positive (n : ℕ) : 0 < positions L n := by
  have h : 0 < L.v n := lt_of_lt_of_le (by positivity) (L.cube n)
  unfold positions cases guesses block depth TargetReductionPacket.number TargetReductionConcentration.copies
  positivity

def pick (n : ℕ) (z : Bits (coins L n)) : Fin (positions L n) :=
  let q := (binary _ z).val
  if h : q < positions L n then ⟨q,h⟩ else ⟨0,positive L n⟩

def coord (n : ℕ) (z : Bits (coins L n)) : Choice (L.v n) n :=
  (selector (L.v n) n).symm (pick L n z)

def make (n : ℕ) (y : Bits (L.v n)) (x : Bits (data L n))
    (z : Bits (coins L n)) (k : Bits (keys L n)) : Bits (tape L n) :=
  append (append (append y x) z) k

abbrev Parts (n : ℕ) :=
  (Bits (L.v n) × Bits (data L n)) × (Bits (coins L n) × Bits (keys L n))

def parts (n : ℕ) (w : Bits (tape L n)) : Parts L n :=
  let p := splitTape (second L n) (keys L n) w
  let s := splitTape (first L n) (coins L n) p.1
  (splitTape (L.v n) (data L n) s.1,s.2,p.2)

theorem made (n : ℕ) (y : Bits (L.v n)) (x : Bits (data L n))
    (z : Bits (coins L n)) (k : Bits (keys L n)) :
    parts L n (make L n y x z k) = ((y,x),(z,k)) := by
  simp only [make,parts,second,first,split_append]

def altered (n : ℕ) (p : Parts L n) : Bits (keys L n) :=
  (family (L.g n) n).edit (coord L n p.2.1) p.1.1 p.2.2 p.1.2

def pre : Transform (tape L) (query L) := fun n w =>
  let p := parts L n w
  append (altered L n p) p.1.2

def post : Function2 (tape L) (data L) L.v := fun n w r =>
  let p := parts L n w
  (family (L.g n) n).read (coord L n p.2.1) (altered L n p) r

variable {X : Type} {r n : X → ℕ} {u : X → Word}
    {w : ∀ x, Bits (tape L (n x))} {z : ∀ x, Bits (coins L (n x))}

theorem pick_code (h : Fits r u) (N : Num r u n) (Z : BitCode r u z) :
    Num r u (fun x => (pick L (n x) (z x)).val) := by
  have P := invoke (caseCode L.program) h N
  have A := ResponseSamplerSelect.rank (t := z) h P Z
  apply WordAlgorithmSum.numEq (WordAlgorithmSum.testLt h A P A (number h 0))
  intro x
  simp only [pick,positions]
  split <;> simp_all only

theorem parse (h : Fits r u) (N : Num r u n) (W : BitCode r u w) :
    let p := fun x => parts L (n x) (w x)
    BitCode r u (fun x => (p x).1.1) ∧ BitCode r u (fun x => (p x).1.2) ∧
    BitCode r u (fun x => (p x).2.1) ∧ BitCode r u (fun x => (p x).2.2) := by
  have K := invoke (keyCode L.program) h N
  have S := invoke (choiceCode L.program) h N
  have D := invoke (inputCode L.program) h N
  obtain ⟨A,B⟩ := pieces (v := w) (a := fun x => second L (n x)) h K W
  obtain ⟨E,F⟩ := pieces (a := fun x => first L (n x)) h S A
  obtain ⟨G,H⟩ := pieces (a := fun x => L.v (n x)) h D E
  exact ⟨G,H,F,B⟩

end
end OwfCommit.TargetReductionTape
