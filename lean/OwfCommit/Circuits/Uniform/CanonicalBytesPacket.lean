import OwfCommit.Circuits.GateLists.Frames

/-!
# Typed and native readers for the canonical circuit format

The typed reader recovers a width and a list of well-placed instructions
and checks that they re-encode to exactly the supplied tape. A second
reader uses the Cslib placement parser on every raw instruction. They
accept the same tapes and return identical placed circuits.
-/
namespace OwfCommit.CanonicalCircuit

open Cslib.Quantum (Circuit)
open CircuitFrames (unpack unpack_pack read read_serial)
open FrontierCircuit (Legal program interpret parse_emit encode_parse)
open FiniteGateSet (RawStep decodeStep)
open VerifierInputWalk (Steps)
open GateStream (rawStep encodeStep)
open WordAlgorithmSequence (serial)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 740000

structure Packet where
  width : ℕ
  word : Steps width

namespace Packet

variable (P : Packet)

def commands : List RawStep := P.word.map rawStep

def code : Message := describe P.width P.commands

theorem legal : Legal P.width P.commands := FrontierCircuit.legal P.word

noncomputable def circuit : Circuit P.width := program P.width P.commands

noncomputable def placed : Σ q, Circuit q := ⟨P.width,P.circuit⟩

theorem circuit_eq : P.circuit = interpret P.word := parse_emit P.word

theorem fixed : Circuit.IsOver FrontierCircuit.alphabet P.circuit := by
  rw [circuit_eq]
  exact FrontierCircuit.isOver _

theorem length : P.circuit.length = P.commands.length := by
  rw [circuit_eq,FrontierCircuit.interpret_length,commands,List.length_map]

theorem size : P.width + P.circuit.length + 2 ≤ P.code.length := by
  rw [length,code,describe,WordAlgorithmPair.pack_len,serial,WordAlgorithmPair.pack_len]
  omega

end Packet

private def unpacked (p : ℕ × Message) : Packet := ⟨p.1,read p.1 p.2⟩

def candidate (w : Message) : Packet := unpacked (unpack w)

@[simp] theorem candidate_code (P : Packet) : candidate P.code = P := by
  rw [candidate,Packet.code,describe,unpack_pack]
  simp only [unpacked,Packet.commands,read_serial]

def decode (w : Message) : Option Packet :=
  if (candidate w).code = w then some (candidate w) else none

@[simp] theorem decode_code (P : Packet) : decode P.code = some P := by
  simp [decode]

theorem decode_iff {w : Message} {P : Packet} : decode w = some P ↔ w = P.code := by
  constructor
  · unfold decode
    split
    · intro e
      cases Option.some.inj e
      exact Eq.symm (by assumption)
    · simp
  · rintro rfl
    exact decode_code _

theorem Packet.code_injective : Function.Injective Packet.code :=
  Function.LeftInverse.injective candidate_code

def raw (w : Message) : ℕ × List RawStep :=
  let p := unpack w
  (p.1,CircuitFrames.steps p.2)

@[simp] theorem raw_describe (q : ℕ) (l : List RawStep) : raw (describe q l) = (q,l) := by
  simp [raw,describe]

theorem describe_eq_iff {q r : ℕ} {g h : List RawStep} :
    describe q g = describe r h ↔ q = r ∧ g = h := by
  constructor
  · intro e
    simpa only [raw_describe,Prod.mk.injEq] using congrArg raw e
  · rintro ⟨rfl,rfl⟩
    rfl

def fromCommands (q : ℕ) (l : List RawStep) : Packet :=
  ⟨q,l.filterMap (decodeStep q)⟩

theorem fromCommands_eq (q : ℕ) (l : List RawStep) (h : Legal q l) :
    (fromCommands q l).commands = l := encode_parse l h

theorem decode_describe (q : ℕ) (l : List RawStep) (h : Legal q l) :
    decode (describe q l) = some (fromCommands q l) := by
  rw [decode_iff,Packet.code,fromCommands_eq q l h]
  rfl

theorem decode_describe_iff (q : ℕ) (l : List RawStep) :
    (decode (describe q l)).isSome ↔ Legal q l := by
  constructor
  · intro h
    obtain ⟨P,t⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨rfl,rfl⟩ := describe_eq_iff.mp (decode_iff.mp t)
    exact P.legal
  · intro h
    rw [decode_describe q l h]
    rfl

theorem decode_size {w : Message} {P : Packet} (h : decode w = some P) :
    P.width + P.circuit.length + 2 ≤ w.length := by
  rw [decode_iff.mp h]
  exact P.size

private noncomputable def assemble (w : Message) (p : ℕ × List RawStep) :
    Option (Σ q, Circuit q) :=
  if describe p.1 p.2 = w then
    (p.2.mapM (FrontierCircuit.read p.1)).map fun C => ⟨p.1,C⟩
  else none

/-- This parser checks every raw gate with the external placed-gate reader. -/
noncomputable def readCircuit (w : Message) : Option (Σ q, Circuit q) := assemble w (raw w)

open scoped Classical in
private theorem all_read (q : ℕ) (l : List RawStep) :
    l.mapM (FrontierCircuit.read q) =
      if Legal q l then some (program q l) else none := by
  induction l with
  | nil => simp [Legal,program]
  | cons s l ih =>
    have cons : Legal q (s::l) ↔ (FrontierCircuit.read q s).isSome ∧ Legal q l := by
      simp [Legal]
    by_cases valid : Legal q l <;> cases head : FrontierCircuit.read q s <;>
      simp [List.mapM_cons,head,ih,cons,valid,program]

theorem readCircuit_iff {w : Message} {C : Σ q, Circuit q} :
    readCircuit w = some C ↔ ∃ P : Packet, w = P.code ∧ C = P.placed := by
  constructor
  · unfold readCircuit assemble
    split
    · rename_i e
      rw [all_read]
      split
      · rename_i h
        intro ok
        have eq := fromCommands_eq _ _ h
        refine ⟨fromCommands (raw w).1 (raw w).2,?_,?_⟩
        · rw [Packet.code,eq]
          exact e.symm
        · rw [Packet.placed,Packet.circuit,eq]
          exact (Option.some.inj ok).symm
      · simp
    · simp
  · rintro ⟨P,rfl,rfl⟩
    rw [readCircuit,Packet.code,raw_describe]
    simp only [assemble,ite_true,all_read,ite_eq_left P.legal]
    rfl

theorem readCircuit_eq (w : Message) : readCircuit w = (decode w).map Packet.placed := by
  apply Option.ext
  intro C
  rw [readCircuit_iff,Option.map_eq_some_iff]
  simp only [decode_iff,eq_comm (a := C)]

end OwfCommit.CanonicalCircuit
