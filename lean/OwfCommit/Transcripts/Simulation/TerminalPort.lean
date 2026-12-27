import OwfCommit.Transcripts.Simulation.TerminalCompile
import OwfCommit.Transcripts.Encoding.Cost

/-!
# A uniform NAND family for the terminal write

At fixed register capacity B and packet capacity L, the same circuit
handles all terminal queries. The circuit consumes the raw packet itself
in a delimited slot. A single generator works for all B and L.
-/
namespace OwfCommit.TranscriptBridge.Terminal
open TranscriptBuffer
open WordAlgorithmCalc WordAlgorithmGrowth
open CircuitBoolean (Layout)
open CircuitBoolean.Clock (pad decode_pad)
open StackProgramUnary (ones)
open StackProgramCompose (Outputs)
open UniformWordMachine (Machine)
open WordAlgorithmJoin (number plus)
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmSlice (drop take)
open WordAlgorithmPair (pack)
open WordAlgorithmFrame (leading leading_pack)
open private OwfCommit.TranscriptBuffer.body_pack from OwfCommit.Transcripts.Encoding.Port
set_option maxHeartbeats 460000
set_option backward.isDefEq.respectTransparency false

def input (B L : ℕ) (w : Message) (a : Register B) : Message := pack B (bits a ++ pad L w)

def width (B L : ℕ) := 2*B + L + 4

theorem input_length (B L : ℕ) (w : Message) (a : Register B) :
    (input B L w a).length = width B L := by
  simp only [input,WordAlgorithmPair.pack_len,List.length_append,bits_length,
    CircuitBoolean.Clock.pad_length,width]
  omega

def port (f : Message → Message) (z : Message) : Message :=
  let B := leading z
  append B ((body z).take (B+2)) (f (CircuitNP.decode ((body z).drop (B+2))))

theorem port_exact (f : Message → Message) (B L : ℕ) (w : Message) (a : Register B) :
    port f (input B L w a) = bits (writeBlock f B (w.take L) a) := by
  have t := List.take_left (l₁ := bits a) (l₂ := pad L w)
  have d := List.drop_left (l₁ := bits a) (l₂ := pad L w)
  rw [bits_length] at t d
  simp only [port,input,OwfCommit.TranscriptBuffer.body_pack,leading_pack,t,d,decode_pad,writeBlock,bits_load]

theorem port_word {f : Message → Message} (h : Computes List.length id f) :
    Computes List.length id (port f) := by
  have F : Fits List.length (id : Message → Message) := self _
  have inp := identity List.length (id : Message → Message)
  have B := WordAlgorithmScan.prefixLen F inp
  have tail := drop F inp (plus F B (number F 1))
  have n := plus F B (number F 2)
  have arg := MachineNP.Prepare.decode F (drop F tail n)
  have call := arg.compose (f := fun z => CircuitNP.decode ((body z).drop (leading z+2)))
    h (fits_of_computes arg F)
  exact TranscriptBuffer.Program.append_word F B (take F tail n) call

structure Writer where
  transform : Message → Message
  accurate : Spec transform
  layout : ∀ n, Layout n
  generator : Machine
  emits : ∀ n, Outputs generator n (ones n) (layout n).encode
  correct : ∀ z : Message, CircuitNP.decode ((layout z.length).run z) = port transform z

theorem writer : Nonempty Writer := by
  obtain ⟨f,h,s⟩ := converter
  obtain ⟨L,M,e,c⟩ := (CircuitBoolean.of_computes (port_word h)).direct
  exact ⟨f,s,L,M,e,c⟩

namespace Writer
variable (W : Writer)

def run (B L : ℕ) (w : Message) (a : Register B) :=
  CircuitNP.decode ((W.layout (width B L)).run (input B L w a))

theorem run_eq (B L : ℕ) (w : Message) (a : Register B) :
    W.run B L w a = bits (writeBlock W.transform B (w.take L) a) := by
  unfold run
  rw [← input_length B L w a,W.correct,port_exact]

def step (B L : ℕ) : Write (2^(B+2)) := fun w a =>
  load B (W.run B L w a) (by rw [W.run_eq,bits_length])

theorem step_eq {L : ℕ} {w : Message} (fit : w.length ≤ L) (B : ℕ) (a : Register B) :
    W.step B L w a = writeBlock W.transform B w a := by
  apply bits_injective B
  rw [step,bits_load,W.run_eq,List.take_of_length_le fit]

theorem step_final {L : ℕ} {q : AdaptiveVerifierQuery.Query} (final : Final q)
    (fit : q.encode.length ≤ L) (B : ℕ) (a : Register B) :
    W.step B L q.encode a = feed (update B) a (read q) := by
  rw [W.step_eq fit,handles_write W.accurate B q final]

/-- When no bound is supplied, charge according to the actual input. -/
def dynamic (B : ℕ) : Write (2^(B+2)) := fun w => W.step B w.length w

theorem handles_dynamic (B : ℕ) : Handles (update B) (W.dynamic B) :=
  fun _ final a => W.step_final final le_rfl B a

/-- Include a complete input scan up to and including the end marker,
the port preparation, generator clock, every NAND wire and two passes
over the emitted output slot. -/
def charge (B L : ℕ) (w : Message) :=
  let n := width B L
  w.length + 1 + (stage L w).2 + 4*n + W.generator.fuel n +
    (W.layout n).wireCount + 2*((W.layout n).capacity+1)

theorem charge_bound {L : ℕ} {w : Message} (fit : w.length ≤ L) (B : ℕ) :
    W.charge B L w ≤ 7*width B L + 4*W.generator.fuel (width B L) := by
  let n := width B L
  obtain ⟨z,h,eq⟩ := W.emits n
  obtain ⟨len,spent⟩ := W.generator.run_bounds h
  rw [eq] at len
  have a := (W.layout n).size_le
  have b : (W.layout n).capacity + 1 ≤ (W.layout n).encode.length := by
    rw [CircuitBoolean.Layout.encode,WordAlgorithmPair.pack_len]
    omega
  have st := (stage_exact L w).2
  have le : L+1 ≤ n := by unfold n width; omega
  change w.length + 1 + (stage L w).2 + 4*n + W.generator.fuel n +
    (W.layout n).wireCount + 2*((W.layout n).capacity+1) ≤ 7*n + 4*W.generator.fuel n
  omega

theorem charge_poly {X : Type} {r B L : X → ℕ} {w : X → Message}
    (b : Poly r B) (l : Poly r L) (fit : ∀ x, (w x).length ≤ L x) :
    Poly r (fun x => W.charge (B x) (L x) (w x)) := by
  have n : Poly r (fun x => width (B x) (L x)) :=
    (((const r 2).mul b).add l).add (const r 4)
  exact (((const r 7).mul n).add ((const r 4).mul (n.fuel W.generator))).mono
    fun x => W.charge_bound (fit x) (B x)

end Writer
end OwfCommit.TranscriptBridge.Terminal
