import OwfCommit.Transcripts.Simulation.TerminalPort

/-!
# A uniform word operation for the transcript writer

The record update is obtained from the writer's length-indexed NAND
layouts. This argument applies at every capacity, including overflow
and truncation. It does not require a bound on the decoded transcript.
-/
namespace OwfCommit.TranscriptCircuit

open TranscriptBridge.Terminal (Writer input port input_length)
open TranscriptBuffer (Register bits bits_load start stash ok)
open TranscriptBuffer.Program (pad_word)
open WordAlgorithmCalc (Computes Fits)
open WordAlgorithmJoin (digits number)
open WordAlgorithmRelease (literal putConst)
open WordAlgorithmBit (xorWords)
open WordAlgorithmFlush (fits_of_computes)
open GateArithmeticPacket (cat)
open AdaptiveVerifierQuery (Phase Query)
open NPFastBinary (binary)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 2400

variable {X : Type} {r B L : X → ℕ} {u z : X → Message}

theorem writer_computes (W : Writer) : Computes List.length id (port W.transform) := by
  have circuit : CircuitBoolean.Direct (port W.transform) :=
    ⟨W.layout,W.generator,W.emits,W.correct⟩
  exact circuit.uniform.computes

theorem start_computes (F : Fits r u) (D : Computes r u (digits B)) :
    Computes r u (fun x => bits (start (B x))) := by
  apply ((pad_word F D (literal F [])).seq (putConst r _ [false])).output
  intro x
  rw [start,bits_load,stash,ite_eq_right (by simp)]
  rfl

theorem writer_step_computes (W : Writer) {a : ∀ x, Register (B x)}
    (F : Fits r u) (D : Computes r u (digits B)) (T : Computes r u (digits L))
    (Z : Computes r u z) (S : Computes r u (fun x => bits (a x))) :
    Computes r u (fun x => bits (W.step (B x) (L x) (z x) (a x))) := by
  have I : Computes r u (fun x => input (B x) (L x) (z x) (a x)) :=
    WordAlgorithmPair.mk F D (cat F S (pad_word F T Z))
  have run := I.compose (f := fun x => input (B x) (L x) (z x) (a x))
    (writer_computes W) (fits_of_computes I F)
  apply run.output
  intro x
  rw [Writer.step,bits_load,Writer.run,← W.correct,input_length]

private theorem of_xor {m : ℕ} (a b : Bits m) :
    (List.ofFn fun i => (a i).xor (b i)) = List.zipWith (· ^^ ·) (List.ofFn a) (List.ofFn b) := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [List.ofFn_succ]
    exact congrArg (List.cons (a 0 ^^ b 0)) (ih (fun i => a i.succ) (fun i => b i.succ))

theorem slot_xor_computes (W : Writer) (F : Fits r u) (Z : Computes r u z)
    (D : Computes r u (digits B)) :
    Computes r u (fun x => List.zipWith (· ^^ ·)
      (bits (W.step (B x) (B x) (z x) (start (B x)))) (bits (start (B x)))) := by
  let initial := fun x => start (B x)
  let final := fun x => W.step (B x) (B x) (z x) (initial x)
  have S := start_computes F D
  have T := writer_step_computes W (a := initial) F D D Z S
  have H := xorWords (n := fun x => B x + 2)
    (f := fun x => (binary (B x+2)).symm (final x))
    (g := fun x => (binary (B x+2)).symm (initial x)) F T S
  exact H.output (fun _ => of_xor ..)

def terminalFlag : Phase → Bool
  | .deliver _ | .abort => true
  | .reply .. | .challenge => false

theorem terminal_first (q : Query) : q.encode.take 1 = [terminalFlag q.phase] := by
  cases q with
  | mk j h s p => cases p <;> rfl

theorem terminal_flag_computes {Q : X → Query} (F : Fits r u)
    (Z : Computes r u (fun x => (Q x).encode)) :
    Computes r u (fun x => [terminalFlag (Q x).phase]) :=
  (WordAlgorithmSlice.take F Z (number F 1)).output fun x => terminal_first (Q x)

end OwfCommit.TranscriptCircuit
