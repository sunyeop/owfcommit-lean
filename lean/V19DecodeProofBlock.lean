import V19DecodeProofList

/-! Three-list decoder with exact rejection by comparison with a canonical encoding. Correct for all input strings. -/
namespace OwfCommit.V19DecodeProofBlock

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofFlush V19RoutineProofGrowth V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofTable (room lift source extended)
open V19CircuitProofPacket (cat)
open V19UniformWordMachine (Machine Result)
open V19HonestProofBits (len width)
open V19RoutineProofPredicate (Checks branch natEq natLt iteWord transfer)
open V19RoutineProofSum (numEq)
open V19RoutineProofEqual (words)
open V19RoutineProofFrame (leading leading_pack)
open V19RoutineProofScan (prefixLen wrap project)
open V19RoutineProofSequence (serial chunk total cost Data)
open V19FiniteGateSet
open V19GateStream (Block rawStep encodeStep encodeWord)
open SimulatorCost (Step)
open V19DecodeProofField (tag flag after gate peek first suffix unary)
open V19DecodeProofWalk (Steps Cursor piece next walk read)
open GraphWire (frame)
open V19DecodeProofList (Commands scan code)
open V19GateStream (encode encodeRaw)
open V19DecodeProofField (unary_append after_pack)
open V19DecodeProofWalk (read_ok)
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

theorem accepts (v : Word) : (v = encode (candidate v)) ↔ (V19GateStream.decode v).isSome = true := by
  constructor
  · intro h
    rw [V19CanonicalGateStream.decode_iff.mpr h]
    rfl
  · intro h
    obtain ⟨b,e⟩ := Option.isSome_iff_exists.mp h
    rw [V19CanonicalGateStream.encode_of_decode e,recover]

theorem result (v : Word) :
    V19GateStream.decode v = if v = encode (candidate v) then some (candidate v) else none := by
  split
  · exact V19CanonicalGateStream.decode_iff.mpr ‹_›
  · rename_i h
    rw [accepts] at h
    cases z : V19GateStream.decode v <;> simp_all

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
    Computes r u (fun x => [(V19GateStream.decode (v x)).isSome]) := by
  apply (words input V ((fields input V).bytes input)).output
  intro x
  simp only [accepts]
  cases (V19GateStream.decode (v x)).isSome <;> rfl

theorem typed (input : Fits r u) (V : Computes r u v)
    (ok : ∀ x, V19GateStream.decode (v x) = some (b x)) : Fields r u b := by
  have eq : (fun x => candidate (v x)) = b := by
    funext x
    rw [V19CanonicalGateStream.encode_of_decode (ok x),recover]
  exact eq ▸ fields input V

end OwfCommit.V19DecodeProofBlock
