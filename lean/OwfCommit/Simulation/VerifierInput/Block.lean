import OwfCommit.Simulation.VerifierInput.List

/-! Three-list decoder with exact rejection by comparison with a canonical encoding. Correct for all input strings. -/
namespace OwfCommit.VerifierInputBlock

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmFlush WordAlgorithmGrowth WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticTable (room lift source extended)
open GateArithmeticPacket (cat)
open UniformWordMachine (Machine Result)
open HonestImplementationBits (len width)
open WordAlgorithmPredicate (Checks branch natEq natLt iteWord transfer)
open WordAlgorithmSum (numEq)
open WordAlgorithmEqual (words)
open WordAlgorithmFrame (leading leading_pack)
open WordAlgorithmScan (prefixLen wrap project)
open WordAlgorithmSequence (serial chunk total cost Data)
open FiniteGateSet
open GateStream (Block rawStep encodeStep encodeWord)
open SimulatorCost (Step)
open VerifierInputField (tag flag after gate peek first suffix unary)
open VerifierInputWalk (Steps Cursor piece next walk read)
open GraphWire (frame)
open VerifierInputList (Commands scan code)
open GateStream (encode encodeRaw)
open VerifierInputField (unary_append after_pack)
open VerifierInputWalk (read_ok)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def candidate (v : Word) : Block :=
  let q := leading v
  let a := read q (after v)
  let b := read q a.2
  let c := read q b.2
  ⟨q,a.1,b.1,c.1⟩

theorem recover (b : Block) : candidate (encode b) = b := by
  obtain ⟨p,a,b,c⟩ := b
  simp only [encode,encodeRaw,Block.raw,List.append_assoc]
  rw [unary_append]
  unfold candidate
  rw [leading_pack,after_pack]
  simp only [read_ok]
  have z := read_ok c []
  rw [List.append_nil] at z
  rw [z]

theorem accepts (v : Word) : (v = encode (candidate v)) ↔ (GateStream.decode v).isSome = true := by
  constructor
  · intro h
    rw [CanonicalGateStream.decode_iff.mpr h]
    rfl
  · intro h
    obtain ⟨b,e⟩ := Option.isSome_iff_exists.mp h
    rw [CanonicalGateStream.encode_of_decode e,recover]

theorem result (v : Word) :
    GateStream.decode v = if v = encode (candidate v) then some (candidate v) else none := by
  split
  · exact CanonicalGateStream.decode_iff.mpr ‹_›
  · rename_i h
    rw [accepts] at h
    cases z : GateStream.decode v <;> simp_all

variable {X : Type} {r n q : X → ℕ} {u v w : X → Word}
variable {b : X → Block}

structure Fields (r : X → ℕ) (u : X → Word) (b : X → Block) : Prop where
  qubits : Computes r u (digits fun x => (b x).qubits)
  forward : Commands r u (fun x => (b x).raw.forward)
  matchPhase : Commands r u (fun x => (b x).raw.matchPhase)
  zeroPhase : Commands r u (fun x => (b x).raw.zeroPhase)

theorem Fields.restrict {Y : Type} (B : Fields r u b) (p : Y → X) :
    Fields (fun y => r (p y)) (fun y => u (p y)) (fun y => b (p y)) :=
  ⟨B.qubits.restrict p,B.forward.restrict p,B.matchPhase.restrict p,B.zeroPhase.restrict p⟩

theorem Fields.bytes (B : Fields r u b) (input : Fits r u) :
    Computes r u (fun x => encode (b x)) :=
  cat input (cat input (cat input (unary input B.qubits) (code input B.forward))
    (code input B.matchPhase)) (code input B.zeroPhase)

theorem fields (input : Fits r u) (V : Computes r u v) : Fields r u (fun x => candidate (v x)) := by
  have Q := prefixLen input V
  obtain ⟨A,tailA⟩ := scan input (suffix input V) Q
  obtain ⟨B,tailB⟩ := scan input tailA Q
  exact ⟨Q,A,B,(scan input tailB Q).1⟩

theorem valid (input : Fits r u) (V : Computes r u v) :
    Computes r u (fun x => [(GateStream.decode (v x)).isSome]) := by
  apply (words input V ((fields input V).bytes input)).output
  intro x
  simp only [accepts]
  cases (GateStream.decode (v x)).isSome <;> rfl

theorem typed (input : Fits r u) (V : Computes r u v)
    (ok : ∀ x, GateStream.decode (v x) = some (b x)) : Fields r u b := by
  have eq : (fun x => candidate (v x)) = b := by
    funext x
    rw [CanonicalGateStream.encode_of_decode (ok x),recover]
  exact eq ▸ fields input V

end OwfCommit.VerifierInputBlock
