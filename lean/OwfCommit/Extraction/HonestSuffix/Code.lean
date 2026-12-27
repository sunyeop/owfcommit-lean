import OwfCommit.Extraction.HonestSuffix.Bit
import OwfCommit.Extraction.HonestSuffix.Tape
import OwfCommit.Recording.ResponseSampler.Option
import OwfCommit.Opening.SenderCircuit.Serve
import OwfCommit.Protocol.HonestImplementation.Stop

/-! Frame a full ordered history and the current sender control so that
the next pivot can recover them independently. -/
namespace OwfCommit.HonestSuffixCode

open ClassicalInteraction
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin
open WordAlgorithmRelease (literal)
open WordAlgorithmTrace (record)
open WordAlgorithmHistory (History)
open GateArithmeticPacket (cat)
open WordAlgorithmScan (wrap project)
open ResponseSamplerData (Access Serves)
open ResponseSamplerOption (encode byCode)
open HonestSuffixBit (Coord Sent single)
open GraphWire (frame)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

abbrev Point := Coord Message
abbrev Report := Option (Message × Point)

def point (q : Point) := frame (record q.1) ++ q.2
def cell (x : Message × Point) := frame x.1 ++ point x.2
def entry (x : Bool × Point) := x.1 :: point x.2
def payload {m w : ℕ} (x : InteractiveHashing.PublicTranscript m w × Point) :=
  frame (HonestSuffixTape.pack x.1) ++ point x.2

variable {X : Type} {r : X → ℕ} {u v : X → Word}
    {q : X → Point} {a : X → Message × Point} {b : X → Bool × Point}

theorem make (input : Fits r u) (T : History r u (fun x => (q x).1))
    (C : Computes r u (fun x => (q x).2)) : Computes r u (fun x => point (q x)) :=
  cat input (wrap input T) C

theorem fields (input : Fits r u) (Q : Computes r u (fun x => point (q x))) :
    History r u (fun x => (q x).1) ∧ Computes r u (fun x => (q x).2) :=
  project input Q

theorem parts (input : Fits r u) (A : Computes r u (fun x => cell (a x))) :
    Computes r u (fun x => (a x).1) ∧ Computes r u (fun x => point (a x).2) :=
  project input A

theorem entryParts (input : Fits r u) (B : Computes r u (fun x => entry (b x))) :
    Computes r u (fun x => [(b x).1]) ∧ Computes r u (fun x => point (b x).2) :=
  ⟨WordAlgorithmSlice.take input B (number input 1),WordAlgorithmSlice.drop input B (number input 1)⟩

theorem split {m w : X → ℕ} {y : ∀ x, InteractiveHashing.PublicTranscript (m x) (w x) × Point}
    (input : Fits r u) (Y : Computes r u (fun x => payload (y x))) :
    Computes r u (fun x => HonestSuffixTape.pack (y x).1) ∧ Computes r u (fun x => point (y x).2) :=
  project input Y

def sent (x : Sent Message) := frame x.1 ++ x.2

theorem sent_eq (o : Option (Sent Message)) :
    SenderCircuitObserver.encode o = encode sent o := by
  rcases o with _ | ⟨_,_⟩ <;> rfl

def Shape (shape : Message → Bool) : Prop :=
  ∀ {Y : Type} {s : Y → ℕ} {z m : Y → Word},
    Fits s z → Computes s z m → Computes s z (fun y => [shape (m y)])

theorem empty : Shape List.isEmpty := by
  intro _ _ _ _ H M
  exact HonestImplementationPeek.if_empty H M

theorem unit : Shape single := by
  intro _ _ _ m H M
  apply (WordAlgorithmPredicate.natEq H (HonestImplementationBits.len H M) (number H 1)).output
  intro x
  change [decide ((m x).length = 1)] = [(m x).length == 1]
  exact congrArg (fun b => [b]) (Bool.eq_iff_iff.mpr (by simp))

theorem answer {o : X → Report} (input : Fits r u)
    (E : Computes r u (fun x => encode cell (o x))) :
    Computes r u (fun x => encode entry (HonestSuffixBit.answer (o x))) := by
  apply byCode (o := o) (e := fun _ => cell) input E
  · intro Y a f h A
    have D := input.restrict a
    obtain ⟨M,Q⟩ := parts (a := f) D A
    have B := HonestImplementationPeek.at_head D M
    have out := cat D (literal D [true]) (cat D B Q)
    apply (WordAlgorithmBit.byBit D (unit D M) out (literal D [false])).output
    intro i
    rw [h i]
    change (if single (f i).1 then true :: (f i).1.headD false :: point (f i).2 else [false]) = _
    rcases e : (f i) with ⟨_ | ⟨b,_ | ⟨_,_⟩⟩,_⟩ <;> rfl
  · intro Y a h
    exact (literal (input.restrict a) [false]).output (fun i => by rw [h i]; rfl)

open PublicHashKey (Index)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open HonestSuffixBit (relay)

variable {d : ℕ → ℕ} {f : FunctionFamily d} {F : NativeTargetHash.Family} {I : Index F}
    (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) {n : X → ℕ} {t : X → Transcript}

local notation "valid₀" => (ExchangeGrammar.rule I.wire f).valid

include hf C W in
theorem check {o : X → Option (Sent Message)} {shape : Message → Bool}
    (input : Fits r u) (N : Computes r u (digits n)) (T : History r u t)
    (V : Computes r u v) (S : Shape shape) (E : Computes r u (fun i => SenderCircuitObserver.encode (o i))) :
    Computes r u (fun i => encode cell (relay (valid₀ (n i)) (t i) (v i) shape (o i))) := by
  have R := E.output (w := fun i => encode sent (o i)) (fun i => sent_eq _)
  apply byCode (o := o) (e := fun _ => sent) input R
  · intro Y a p h P
    have D := input.restrict a
    obtain ⟨M,U⟩ := project (v := fun y => (p y).1) (w := fun y => (p y).2) D P
    have T' := WordAlgorithmHistory.concat D (T.restrict a)
      (WordAlgorithmHistory.singleton D M (V.restrict a))
    have G := HonestImplementationBits.both D (S D M)
      (HonestImplementationStop.valid hf C W D (N.restrict a) T')
    have out := cat D (literal D [true]) (cat D (wrap D M) (cat D (wrap D T') U))
    apply (WordAlgorithmBit.byBit D G out (literal D [false])).output
    intro y
    rw [h y]
    simp only [relay,Option.bind_some]
    split <;> rfl
  · intro Y a h
    exact (literal (input.restrict a) [false]).output (fun i => by rw [h i]; rfl)

end
end OwfCommit.HonestSuffixCode
