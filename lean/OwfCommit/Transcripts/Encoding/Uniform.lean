import OwfCommit.Transcripts.Encoding.Port

/-!
# A single P-uniform NAND family for writing and reading the log

The generator receives only unary input length. Register width, command,
register content, field values and requested position are all ordinary
input bits. The total specifications below hold on every binary string.
-/
namespace OwfCommit.TranscriptBuffer
open StackProgramCode (Word)
open CircuitBoolean (Direct)
open CircuitBoolean.Clock (pad pad_eq)
open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin (digits number plus)
open WordAlgorithmRelease (literal putConst)
open WordAlgorithmSlice (drop take discard)
open WordAlgorithmScan (prefixLen scan read field wrap)
open WordAlgorithmPredicate (iteWord natLt)
open WordAlgorithmEqual (words)
open GateArithmeticPacket (cat)
open HonestImplementationBits (len)
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

namespace Program
variable {X : Type} {r b i : X → ℕ} {u v w : X → Word} {f : X → Fields}

structure Ready (r : X → ℕ) (u : X → Word) (f : X → Fields) : Prop where
  tag : Computes r u (fun x => (f x).tag)
  edge : Computes r u (fun x => (f x).edge)
  input : Computes r u (fun x => (f x).input)
  reply : Computes r u (fun x => (f x).reply)

theorem Ready.encode (F : Fits r u) (h : Ready r u f) :
    Computes r u (fun x => (f x).encode) :=
  cat F (cat F (cat F (wrap F h.tag) (wrap F h.edge)) (wrap F h.input)) (wrap F h.reply)

theorem pad_word (F : Fits r u) (B : Computes r u (digits b)) (V : Computes r u v) :
    Computes r u (fun x => pad (b x) (v x)) := by
  have part := take F V B
  have zeros := WordAlgorithmBit.uniformBits F
    (WordAlgorithmSub.minus F B (len F part)) false
  exact (cat F part (zeros.seq (putConst r _ [true]))).output fun _ => (pad_eq ..).symm

theorem Ready.slots (F : Fits r u) (B : Computes r u (digits b)) (h : Ready r u f) :
    Computes r u (fun x => TranscriptBuffer.slots (b x) (f x)) := by
  have n := plus F B (number F 1)
  exact cat F (cat F (cat F (pad_word F n h.tag) (pad_word F n h.edge))
    (pad_word F n h.input)) (pad_word F n h.reply)

theorem slot_word (F : Fits r u) (B : Computes r u (digits b)) (V : Computes r u v) :
    Computes r u (fun x => slot (b x) (v x)) :=
  MachineNP.Prepare.decode F (take F V (plus F B (number F 2)))

theorem unslot_word (F : Fits r u) (B : Computes r u (digits b)) (V : Computes r u v) :
    Ready r u (fun x => unslot (b x) (v x)) := by
  have s := plus F B (number F 2)
  have t := drop F V s
  have z := drop F t s
  exact ⟨slot_word F B V,slot_word F B t,slot_word F B z,slot_word F B (drop F z s)⟩

theorem first_word (F : Fits r u) (V : Computes r u v) : Ready r u (fun x => first (v x)) :=
  ⟨(read F V).1,field F V (number F 1),field F V (number F 2),field F V (number F 3)⟩

theorem append_word (F : Fits r u) (B : Computes r u (digits b)) (V : Computes r u v)
    (W : Computes r u w) : Computes r u (fun x => append (b x) (v x) (w x)) := by
  have old := MachineNP.Prepare.decode F (V.seq (discard _ v))
  have more := cat F old W
  have bad := words F (take F V (number F 1)) (literal F [true])
  have fail := (pad_word F B (literal F [])).seq (putConst r _ [true])
  have good := (pad_word F B more).seq (putConst r _ [false])
  exact iteWord F bad fail (iteWord F (natLt F B (len F more)) fail good)

theorem inspect_word (F : Fits r u) (B : Computes r u (digits b)) (V : Computes r u v)
    (I : Computes r u (digits i)) :
    Computes r u (fun x => inspect (b x) (v x) (i x)) := by
  have old := MachineNP.Prepare.decode F (V.seq (discard _ v))
  have rest := scan F old (WordAlgorithmMul.times F (number F 4) I)
  have bad := words F (take F V (number F 1)) (literal F [true])
  have done := words F rest (literal F [])
  have payload := (first_word F rest).slots F B
  exact iteWord F bad (literal F [true])
    (iteWord F done (literal F [false,false]) (payload.seq (putConst r _ [false,true])))

end Program

theorem computes : Computes List.length id operate := by
  have F : Fits List.length (id : Message → Message) := self _
  have input := identity List.length (id : Message → Message)
  have B := prefixLen F input
  have z := drop F input (plus F B (number F 1))
  have flag := words F (take F z (number F 1)) (literal F [true])
  have t := z.seq (discard _ _)
  have n := plus F B (number F 2)
  have s := take F t n
  have f := Program.unslot_word F B (drop F t n)
  exact iteWord F flag (Program.inspect_word F B s (len F f.edge))
    (Program.append_word F B s (f.encode F))

/-- One machine emits each complete NAND layout from unary input length.
For a fixed B this is exactly the same layout on all reads and writes. -/
theorem direct : Direct operate := (CircuitBoolean.of_computes computes).direct

end OwfCommit.TranscriptBuffer
