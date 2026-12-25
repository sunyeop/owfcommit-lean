import V19GaugeProofGram
import V19HeavyCyclicOperations
import V19PadProofInput
import V19FiniteGateSet

/-! Classical labels for the measured source recorder. -/
namespace OwfCommit.V19ResponderProofLabel

open ClassicalInteraction NativeSenderOpening ProverInstruments RecorderInstrument V19PublicKey
open SourceStopExecution SourceStopExecution.Recorder
open V19HeavyFreshTrial (Opened)
open V19HeavyValidOpenings V19HeavyCyclicOperations
open V19FiniteGateSet (basis)
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

abbrev Reading (n b : ℕ) := Record (V19ProtectedMiss.indicesAt n) (2^b)
abbrev Seed (d b : ℕ) := Fin (2^V19SourceExtraction.fingerprintBits d b)
abbrev width (n b : ℕ) := V19Parameters.output n 0 + b + 1

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (n b : ℕ) {padded estimates : ℕ}

/-- The full opening is checked before taking the selected slot. -/
def read (z : Fin padded) (g : Seed (d n) b) (out : Option (Opened I f n)) : Reading n b :=
  if h : z.val < V19ProtectedMiss.sitesAt I f n then
    let site := (⟨z.val,h⟩ : Fin (V19ProtectedMiss.sitesAt I f n))
    if accepted I f n (out.bind id) then
      some (index I f n (out.bind id) site,
        V19LoggedFingerprint.fingerprint (d n) b g (image I f n (out.bind id) site))
    else none
  else none

theorem measured (C : Circuit)
    (J : Instrument (Opened I f n) C.memory)
    (repair : Repair (d := d) n b (estimates := estimates) (padded := padded)
      (C.memory * InstrumentDilation.workspace J))
    (z : Fin padded) (g : Seed (d n) b) :
    (single I f C n b J repair).read z g = V19GaugeProof.Bank.label J (read I f n b z g) := by
  rfl

def encode : Reading n b → Bits (width n b)
  | none => fun _ => false
  | some (z,y) => Fin.cons true
      (V19FairTapeMachine.append ((basis (V19Parameters.output n 0)).symm z) ((basis b).symm y))

def decode (v : Bits (width n b)) : Reading n b :=
  if v 0 then
    let p := TwoPhaseCommitment.splitTape (V19Parameters.output n 0) b (Fin.tail v)
    some (basis (V19Parameters.output n 0) p.1,basis b p.2)
  else none

theorem decode_encode (x : Reading n b) : decode n b (encode n b x) = x := by
  rcases x with _ | ⟨z,y⟩
  · rfl
  · simp [encode,decode,V19PadProofInput.split_append]

def code : Reading n b ↪ Bits (width n b) :=
  ⟨encode n b,Function.LeftInverse.injective (decode_encode n b)⟩

@[simp] theorem decode_code (x : Reading n b) : decode n b (code n b x) = x :=
  decode_encode n b x

@[simp] theorem blank (z : Fin padded) (g : Seed (d n) b) :
    code n b (read I f n b z g none) = fun _ => false := by
  unfold read
  split <;> rfl

end
end OwfCommit.V19ResponderProofLabel

