import OwfCommit.Protocol.HonestImplementation.Peek

/-! A common self-delimiting call interface for the four protocol operations. The final argument occupies the rest of the input. -/
namespace OwfCommit.HonestImplementationWire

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
open WordAlgorithmArray (front)
open WordAlgorithmGather (same every histories)
open HonestImplementationPrefix (entryAt)
open HonestImplementationExecute (Engine provided adapt)
open HonestImplementationPrimitives (Ops)
open HonestImplementationCases (Bit)
open UniformWordMachine (Machine)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def encode (n : ℕ) (t : Transcript) (b : Bool) (coins arg : Word) : Word :=
  pack n (frame (record t) ++ frame coins ++ b :: arg)

def RunsOn (M : Machine) (n : ℕ) (t : Transcript) (b : Bool)
    (coins arg result : Word) : Prop :=
  let v := encode n t b coins arg
  Outputs M v.length v result

theorem encode_len (n : ℕ) (t : Transcript) (b : Bool) (coins arg : Word) :
    (encode n t b coins arg).length =
      n + 2*(record t).length + 2*coins.length + arg.length + 4 := by
  simp only [encode,pack_len,List.length_append,GraphWire.frame_length,List.length_cons]
  omega

variable {X : Type} {n : X → ℕ} {t : X → Transcript} {b : X → Bool}
    {c a v : X → Word}

def packet (n : X → ℕ) (t : X → Transcript) (b : X → Bool) (c a : X → Word) :=
  fun x => encode (n x) (t x) (b x) (c x) (a x)

def clock (u : X → Word) := fun x => (u x).length

structure Input (r : X → ℕ) (u : X → Word) (n : X → ℕ) (t : X → Transcript)
    (b : X → Bool) (c a : X → Word) : Prop where
  fit : Fits r u
  security : Computes r u (digits n)
  trace : History r u t
  bit : Bit r u b
  tape : Computes r u c
  argument : Computes r u a

theorem extract :
    Input (clock (packet n t b c a)) (packet n t b c a) n t b c a := by
  let u := packet n t b c a
  let r := clock u
  let rest := fun x => frame (record (t x)) ++ frame (c x) ++ b x :: a x
  have h : Fits r u := self r
  have N := WordAlgorithmPair.head (a := n) (v := rest) h
  have T := WordAlgorithmPair.tail (a := n) (v := rest) h
  have L : Computes r u (fun x => frame (record (t x)) ++ (frame (c x) ++ b x :: a x)) :=
    T.output (fun _ => List.append_assoc ..)
  obtain ⟨P,R⟩ := WordAlgorithmScan.project h L
  obtain ⟨C,B⟩ := WordAlgorithmScan.project h R
  exact ⟨h,N,P,HonestImplementationPeek.at_head h B,C,drop h B (number h 1)⟩

theorem compile (D : ∀ {r : X → ℕ} {u : X → Word}, Input r u n t b c a → Computes r u v) :
    ∃ M : Machine, ∀ x, RunsOn M (n x) (t x) (b x) (c x) (a x) (v x) := by
  have E := D extract
  exact machine E (fits_of_computes E (self _))

def Verifies (P : BitProtocol) (M : Machine) : Prop :=
  ∀ n t b w, RunsOn M n t b [] w [P.verify n t b w]

def Sends (P : BitProtocol) (M : Machine) : Prop :=
  ∀ n b (s : Bits (P.senderCoins n)) t, RunsOn M n t b (List.ofFn s) [] (P.send n b s t)

def Opens (P : BitProtocol) (M : Machine) : Prop :=
  ∀ n b (s : Bits (P.senderCoins n)) t, RunsOn M n t b (List.ofFn s) [] (P.openBit n b s t)

def Replies (P : BitProtocol) (M : Machine) : Prop :=
  ∀ n (s : Bits (P.receiverCoins n)) t m, RunsOn M n t false (List.ofFn s) m (P.reply n s t m)

structure Implementation (P : BitProtocol) where
  send : Machine
  reply : Machine
  opening : Machine
  verify : Machine
  send_ok : Sends P send
  reply_ok : Replies P reply
  opening_ok : Opens P opening
  verify_ok : Verifies P verify

end OwfCommit.HonestImplementationWire
