import OwfCommit.Circuits.GateLists.Frames

/-!
# Canonical byte decoder for adaptive computations

Try to parse both widths, guard bits, addresses and all gate codes.
Exact re-encoding rejects every noncanonical description, including an
out-of-range wire or trailing bits. Destination uniqueness is checked
before execution. The last theorem gives the exact accepted language.
-/
namespace OwfCommit.CircuitFeedforward

open CircuitFrames (split split_join unpack unpack_pack entries entries_fields read read_serial)
open CircuitDefer (Op Program Descriptor Valid describe)
open FrontierCircuit (emitted)
open WordAlgorithmFields (fields)
open GateStream (rawStep)

set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

def candidate (w : Message) : Descriptor :=
  let x := CircuitFrames.split w
  let y := CircuitFrames.split x.2
  let j := unpack y.2
  let a := unpack j.2
  let b := unpack a.2
  ⟨x.1.headD false,y.1.headD false,j.1,a.1,b.1,CircuitFrames.steps b.2⟩

@[simp] theorem candidate_eq (a : Descriptor) : candidate (instruction a) = a := by
  simp [candidate,instruction]

def inflate (q s : ℕ) (d : Descriptor) : Op q s :=
  let w := d.code.filterMap (FiniteGateSet.decodeStep q)
  if d.quantum then
    .gates (if d.extra then if h : d.j < s then some ⟨d.j,h⟩ else none else none) w
  else if j : d.j < s then
    if d.extra then
      if a : d.a < s ∧ d.a ≠ d.j then
        if b : d.b < s ∧ d.b ≠ d.j then
          .save ⟨d.j,j⟩ (.nand ⟨d.a,a.1⟩ ⟨d.b,b.1⟩ (fun e => a.2 (congrArg Fin.val e))
            (fun e => b.2 (congrArg Fin.val e)))
        else .gates none []
      else .gates none []
    else if i : d.a < q then .save ⟨d.j,j⟩ (.measure ⟨d.a,i⟩) else .gates none []
  else .gates none []

variable {q s : ℕ}

theorem inflate_eq (a : Op q s) : inflate q s (describe a) = a := by
  cases a with
  | gates c w => cases c <;> simp [inflate,describe]
  | save j d =>
    cases d with
    | measure i => simp [inflate,describe]
    | nand a b ne₁ ne₂ =>
      have e : a.val ≠ j.val := fun h => ne₁ (Fin.ext h)
      have f : b.val ≠ j.val := fun h => ne₂ (Fin.ext h)
      simp [inflate,describe,e,f]

def recover (q s : ℕ) (w : Message) := inflate q s (candidate w)

@[simp] theorem recover_eq (a : Op q s) : recover q s (instruction (describe a)) = a := by
  rw [recover,candidate_eq,inflate_eq]

def parse (q s : ℕ) (w : Message) : Program q s :=
  let l := unpack (unpack (unpack w).2).2
  (entries l.1 l.2).map (recover q s)

theorem parse_encode (a : Program q s) : parse q s (encode a) = a := by
  simp only [parse,encode,unpack_pack,body,entries_fields,List.map_ofFn,
    Function.comp_def,recover_eq,List.ofFn_get]

structure Parsed where
  qubits : ℕ
  records : ℕ
  ops : Program qubits records
  valid : Valid ops

def accept (a : Program q s) (w : Message) : Option Parsed :=
  if v : (a.filterMap Op.destination).Nodup then
    if encode a = w then some ⟨q,s,a,v⟩ else none
  else none

def readAt (q s : ℕ) (w : Message) : Option Parsed := accept (parse q s w) w

def decode (w : Message) : Option Parsed :=
  readAt (unpack w).1 (unpack (unpack w).2).1 w

theorem decode_encode (a : Program q s) (v : Valid a) :
    decode (encode a) = some ⟨q,s,a,v⟩ := by
  have Q : (unpack (encode a)).1 = q := by simp only [encode,unpack_pack]
  have S : (unpack (unpack (encode a)).2).1 = s := by simp only [encode,unpack_pack]
  unfold Valid at v
  rw [decode,Q,S,readAt,parse_encode,accept,dite_eq_left v,ite_eq_left rfl]

theorem decode_iff {w : Message} {C : Parsed} :
    decode w = some C ↔ w = encode C.ops := by
  constructor
  · unfold decode readAt accept
    split
    · split
      · intro h
        cases Option.some.inj h
        exact Eq.symm (by assumption)
      · simp
    · simp
  · rintro rfl
    exact decode_encode C.ops C.valid

theorem encode_injective : Function.Injective (@encode q s) :=
  Function.LeftInverse.injective (fun a => parse_encode a)

end OwfCommit.CircuitFeedforward
