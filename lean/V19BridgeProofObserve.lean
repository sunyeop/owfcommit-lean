import V19BridgeProofQuery

/-! Finite gate and observer computations for a live graph send, with the original prover’s timeout and malformed-report behavior. -/
namespace OwfCommit.V19BridgeProofObserve

open ClassicalInteraction
open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofFlush V19RoutineProofGrowth V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofPacket (cat)
open V19UniformWordMachine (Machine Result)
open V19HonestProofBits (len)
open V19RoutineProofSum (numEq)
open V19NPRowCodec (encodeNat encodeTranscript)
open V19RoundProofBinary (encoded number_of_repr)
open V19RoutineProofScan (wrap project scan)
open GraphWire (frame encodeVector)
open V19BridgeProofFields V19BridgeProofQuery
open V19OpeningLiveSend (graphQuery encode)
open V19SharedOpeningProgram (Hardware adaptive adaptivePhysical guarded)
open V19SharedOpening (report observe decodeReport reportFrame)
open V19RoutineProofTotal (output)
open V19DecodeProofReport (save)
open V19UniformSender (memory width)
open V19CircuitProofTable (room)
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

open private OwfCommit.V19OpeningLiveObserver.reframe
  OwfCommit.V19OpeningLiveObserver.decode_reframe from V19OpeningLiveObserver

def packet (n d : ℕ) (f : Saved) (o : Option (Word × Word)) :=
  OwfCommit.V19OpeningLiveObserver.reframe n d f o

theorem packet_eq (n d : ℕ) (f : Saved) (o : Option (Word × Word)) :
    decodeReport (packet n d f o) = o.map (fun (m,c) => (m,encode n d {f with control := c})) :=
  OwfCommit.V19OpeningLiveObserver.decode_reframe ..

def request (H : Hardware) (n j : ℕ) (t : Transcript) (f : Saved) :=
  query n j t (encode n (memory H n) f)

def native (H : Hardware) (n : ℕ) (t : Transcript) (f : Saved) :=
  graphQuery n (memory H n) f t

def op (H : Hardware) (n : ℕ) (t : Transcript) (f : Saved) :=
  adaptivePhysical H n (memory H n) (native H n t f)

def gates (H : Hardware) (n : ℕ) (t : Transcript) (f : Saved) :=
  output (H.gates.run n (native H n t f).encode)

def answer (H : Hardware) (n : ℕ) (t : Transcript) (f : Saved)
    (i : Fin (2^(op H n t f).1.env)) :=
  packet n (memory H n) f (report (guarded H.observer) n (op H n t f).2 i)

theorem asList (v w : Word) :
    reportFrame v w = v.flatMap (fun b => [true,b]) ++ (false::w) := by
  induction v with
  | nil => rfl
  | cons b l ih => simp [reportFrame,ih]

variable {X : Type} {r n d j : X → ℕ} {u v w : X → Word} {f : X → Saved} {t : X → Transcript}

theorem reportEncoding (input : Fits r u) (V : Computes r u v) (W : Computes r u w) :
    Computes r u (fun x => true::reportFrame (v x) (w x)) := by
  have N := len input V
  have h := room input N
  have J := V19CircuitProofTable.index input N
  have L := (V19RoutineProofPair.tail h).seq
    (V.restrict (fun i : Range (fun x => (v x).length) => i.1))
  have B := V19HonestProofBits.unpack (j := fun i => i.2) h L J
  have E := table input N (f := fun x i => [true,(v x).get i]) (cat h (literal h [true]) B)
  apply (cat input (literal input [true]) (cat input E (cat input (literal input [false]) W))).output
  intro x
  have eq := congrArg (List.flatMap (fun b : Bool => [true,b])) (List.ofFn_get (v x))
  simp only [List.ofFn_eq_map,List.flatMap_map] at eq
  rw [asList,eq]
  rfl

theorem packetEncoding {o : X → Option (Word × Word)} (input : Fits r u) (P : Parts r u n d f)
    (V : Computes r u (fun x => save (o x))) :
    Computes r u (fun x => packet (n x) (d x) (f x) (o x)) := by
  obtain ⟨M,C,_⟩ := V19RoutineProofScan.read input V
  have Y := reportEncoding input M (P.replace input C)
  have test := V19RoutineProofPredicate.natLt input (number input 0) (len input V)
  apply (V19RoutineProofPredicate.iteWord input test Y (literal input [])).output
  intro x
  rcases o x with _ | ⟨m,c⟩
  · rfl
  · simp [save,GraphWire.frame_length,packet,OwfCommit.V19OpeningLiveObserver.reframe]

theorem program (H : Hardware) (input : Fits r u)
    (V : Computes r u (fun x => request H (n x) (j x) (t x) (f x))) :
    Computes r u (fun x => gates H (n x) (t x) (f x)) := by
  have raw := V.output (w := fun x => query (n x) (j x) (t x) (encode (n x) (memory H (n x)) (f x))
    ++ []) (fun x => (List.append_nil _).symm)
  obtain ⟨N,T,S,_⟩ := external input raw
  have Q := (separate input S).invoke input T
  exact (V19RoutineProofTotal.machine input H.gates Q N).2.1

theorem logarithm (H : Hardware) (n : ℕ) : Nat.clog 2 (memory H n) = width H n := by
  exact Nat.clog_pow _ _ Nat.one_lt_two

theorem operation (H : Hardware) (input : Fits r u) (N : Computes r u (digits n))
    (Q : Computes r u (fun x => (native H (n x) (t x) (f x)).encode)) :
    Computes r u (digits fun x => (op H (n x) (t x) (f x)).1.env) ∧
    Computes r u (fun x => (op H (n x) (t x) (f x)).2) := by
  have D := numEq (V19DecodeProofSource.source input H N).1
    (g := fun x => Nat.clog 2 (memory H (n x))) (fun _ => (logarithm _ _).symm)
  have W := V19DecodeProofLoad.describe H input Q N (d := fun x => memory H (n x))
    (fun _ => by rw [logarithm]) D
  refine ⟨W.space.output ?_,
    (byBit input W.ready (cat input (literal input [true]) Q) (literal input [false])).output ?_⟩
  all_goals
    intro x
    simp only [digits,op,adaptivePhysical]
    cases adaptive H (n x) (memory H (n x)) (native H (n x) (t x) (f x)).encode <;> rfl

theorem observer (H : Hardware)
    {i : ∀ x, Fin (2^(op H (n x) (t x) (f x)).1.env)}
    (input : Fits r u) (V : Computes r u (fun x => request H (n x) (j x) (t x) (f x)
      ++ encodeNat (i x).val)) :
    Computes r u (fun x => answer H (n x) (t x) (f x) (i x)) := by
  unfold request at V
  obtain ⟨N,T,S,B⟩ := external input V
  have P := separate input S
  have Q := P.invoke input T
  obtain ⟨widths,payload⟩ := operation (t := t) (f := f) H input N Q
  have bits := measured (i := i) input widths B
  have saved := V19DecodeProofReport.label (i := i) input (guarded H.observer) payload N bits
  exact packetEncoding input P saved

end OwfCommit.V19BridgeProofObserve
