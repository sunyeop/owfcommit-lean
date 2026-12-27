import OwfCommit.Hashing.IndexedCircuit.Valid

/-! A single finite machine for every framed key and input. Also give a security-length clock for bounded prefixes. -/
namespace OwfCommit.IndexedHashCircuitMachine

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open PublicHashKey IndexedWireHash
open FairTapeMachine (WidthCode WidthProgram)
open GateStream (unary)
open IndexedHashCircuitEval TwoPhaseCommitment InteractiveHashing
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

structure Query where
  n : ℕ
  key : Word
  data : Word

def query (q : Query) := pack q.n (joinWords q.key q.data)

def size (q : Query) := q.n + q.key.length + q.data.length

variable {F : NativeTargetHash.Family} {I : Index F} (C : Code I)

theorem encoded :
    Fits size query ∧ Computes size query (digits Query.n) ∧
    Computes size query Query.key ∧ Computes size query Query.data := by
  have p := WordAlgorithmGrowth.self size
  have n : Poly size Query.n := p.mono fun q => by unfold size; omega
  have k : Fits size Query.key := p.mono fun q => by unfold size; omega
  have d : Fits size Query.data := p.mono fun q => by unfold size; omega
  have room := joinBound k d
  have full := WordAlgorithmPair.bounded n room
  have both := WordAlgorithmPair.tail full
  have part := WordAlgorithmSlice.split room
  exact ⟨full,WordAlgorithmPair.head full,both.seq part.1,both.seq part.2⟩

include C in
theorem uniform :
    ∃ M : UniformWordMachine.Machine, ∀ q : Query,
      Outputs M (size q) (query q) (I.wire.target q.n q.key q.data) := by
  obtain ⟨input,n,k,d⟩ := encoded
  have hash := IndexedHashCircuitValid.evaluate C input n k d
  exact WordAlgorithmRelease.machine hash (fits_of_computes hash input)

def bounded (I : Index F) (q : Query) := q.key.length ≤ I.wire.width q.n+1 ∧
  q.data.length ≤ F.width q.n+1

include C in
theorem short_clock :
    ∃ M : UniformWordMachine.Machine, ∀ q : Query, bounded I q →
      Outputs M q.n (query q) (I.wire.target q.n q.key q.data) := by
  have N : Fits id (digits id) := fit.mpr (self _)
  obtain ⟨K,D,_⟩ := IndexedHashCircuitEval.widths C N (identity id (digits id))
  have cap := ((self id).add ((WordAlgorithmJoin.size N K).add (const id 1))).add
    ((WordAlgorithmJoin.size N D).add (const id 1))
  let Y := {q : Query // bounded I q}
  let f : Y → Query := Subtype.val
  have len : Poly (fun q => (f q).n) (fun q => size (f q)) := by
    apply (cap.restrict (fun q => (f q).n)).mono
    intro q
    obtain ⟨k,d⟩ := q.property
    exact Nat.add_le_add (Nat.add_le_add_left k _) d
  obtain ⟨input,n,key,data⟩ := encoded
  have go := IndexedHashCircuitValid.evaluate C input n key data
  have fast := (go.restrict f).raise len
  have length := (Poly.restrict input f).raise len
  obtain ⟨M,h⟩ := WordAlgorithmRelease.machine fast (fits_of_computes fast length)
  exact ⟨M,fun q good => h ⟨q,good⟩⟩

def clipped (I : Index F) (n : ℕ) (key data : Word) : Query :=
  ⟨n,key.take (I.wire.width n+1),data.take (F.width n+1)⟩

theorem clipped_eq (n : ℕ) (key data : Word) :
    let q := clipped I n key data
    I.wire.target q.n q.key q.data = I.wire.target n key data := by
  dsimp only [clipped,ProtocolGrid.KeyWire.target]
  rw [show decodeBits (I.wire.width n) (key.take (I.wire.width n+1)) =
      decodeBits (I.wire.width n) key from decodePrefix_eq _ _,
    show decodeBits (F.width n) (data.take (F.width n+1)) =
      decodeBits (F.width n) data from decodePrefix_eq _ _]

include C in
theorem bounded_hash :
    ∃ M : UniformWordMachine.Machine, ∀ n key data,
      Outputs M n (query (clipped I n key data)) (I.wire.target n key data) := by
  obtain ⟨M,h⟩ := short_clock C
  refine ⟨M,fun n key data => ?_⟩
  have e := h (clipped I n key data) ⟨List.length_take_le ..,List.length_take_le ..⟩
  rwa [clipped_eq] at e

end OwfCommit.IndexedHashCircuitMachine
