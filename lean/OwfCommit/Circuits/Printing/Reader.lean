import OwfCommit.Circuits.Uniform.CanonicalBytesValidation

/-!
# Classical access to a native circuit on tape

Three finite tables read the wire count, the gate count and a requested
instruction. Validation has its own total table, even for malformed
words. The instruction at a legal position decodes to exactly the
corresponding placed gate of the external circuit.
-/
namespace OwfCommit.PrintedCircuit.Reader

open CanonicalCircuit (Packet raw raw_describe readCircuit readCircuit_iff)
open CanonicalCircuit.Validation (width count gate raw_eq)
open CircuitFrames (unpack)
open UniformTuringMachine (Polynomial computes_iff)
open WordAlgorithmFrame (value)
open WordAlgorithmScan (skip field)
open WordAlgorithmPair (pack)
open WordAlgorithmJoin (digits)
open WordAlgorithmGrowth (self)
open WordAlgorithmCalc (Fits identity)
open VerifierInputField (peek peek_ok)
open GateStream (encodeStep rawStep)
open FrontierCircuit (read read_eq interpret)
open Cslib.Quantum (Circuit)

open private OwfCommit.CanonicalCircuit.Validation.split_time
  from OwfCommit.Circuits.Uniform.CanonicalBytesValidation

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000

def atIndex (s : Message) (i : ℕ) :=
  peek (value (skip (unpack (unpack s).2).2 i))

def fetch (u : Message) :=
  encodeStep (atIndex (unpack u).2 (unpack u).1)

theorem split :
    Polynomial List.length id (digits fun w : Message => (unpack w).1) ∧
    Polynomial List.length id (fun w : Message => (unpack w).2) := by
  have F : Fits List.length (id : Message → Message) := self _
  obtain ⟨W,T⟩ := OwfCommit.CanonicalCircuit.Validation.split_time F (identity _ _)
  exact ⟨(computes_iff _).mpr W,(computes_iff _).mpr T⟩

theorem access :
    Polynomial List.length id (digits width) ∧
    Polynomial List.length id (digits count) ∧
    Polynomial List.length id fetch := by
  have F : Fits List.length (id : Message → Message) := self _
  obtain ⟨W,T⟩ := OwfCommit.CanonicalCircuit.Validation.split_time F (identity _ _)
  obtain ⟨K,R⟩ := OwfCommit.CanonicalCircuit.Validation.split_time F T
  have G := field F (OwfCommit.CanonicalCircuit.Validation.split_time F R).2 W
  exact ⟨(computes_iff _).mpr W,(computes_iff _).mpr K,
    (computes_iff _).mpr (VerifierInputStep.encode F G)⟩

theorem dimensions (P : Packet) : width P.code = P.width ∧ count P.code = P.circuit.length := by
  have h := (raw_eq P.code).symm.trans (raw_describe P.width P.commands)
  have t := Prod.mk.inj h
  exact ⟨t.1, by simpa only [List.length_ofFn,P.length] using congrArg List.length t.2⟩

theorem entry (P : Packet) (i : ℕ) (hi : i < P.word.length) :
    atIndex P.code i = rawStep P.word[i] := by
  have h := (raw_eq P.code).symm.trans (raw_describe P.width P.commands)
  have e := congrArg (fun l => l[i]?) (Prod.mk.inj h).2
  have k : i < count P.code := by
    rwa [(dimensions P).2,Packet.length,Packet.commands,List.length_map]
  simp only [Packet.commands,List.getElem?_map,List.getElem?_eq_getElem hi,
    List.getElem?_ofFn,k,dite_true,Option.map_some,Option.some.injEq] at e
  exact e

theorem placed (P : Packet) (i : ℕ) (hi : i < P.circuit.length) :
    read P.width (peek (fetch (pack i P.code))) = some P.circuit[i] := by
  have w : i < P.word.length := by
    simpa only [Packet.length,Packet.commands,List.length_map] using hi
  have e (z : FiniteGateSet.RawStep) : peek (encodeStep z) = z := by
    simpa using peek_ok z []
  rw [fetch,CircuitFrames.unpack_pack,e,entry P i w,read_eq]
  simp only [GateStream.decodeStep_rawStep,Option.map_some]
  simp only [Packet.circuit_eq,interpret,List.getElem_map]

theorem native {s : Message} {q : ℕ} {C : Circuit q}
    (h : readCircuit s = some ⟨q,C⟩) :
    width s = q ∧ count s = C.length ∧
    ∀ i (hi : i < C.length), read q (peek (fetch (pack i s))) = some C[i] := by
  obtain ⟨P,rfl,e⟩ := readCircuit_iff.mp h
  unfold Packet.placed at e
  cases e
  exact ⟨(dimensions P).1,(dimensions P).2,placed P⟩

end
end OwfCommit.PrintedCircuit.Reader
