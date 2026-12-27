import OwfCommit.Transcripts.Simulation.TerminalPort
import OwfCommit.Transcripts.Encoding.Generator

/-!
# Uniform generation and aggregate classical cost

The same capacity B bounds each raw input and the aggregate stored
transcript. The generator receives unary public source size only. The
charges include complete raw input scans and initialization and readout
of the register. They do not price the underlying quantum interaction.
-/
namespace OwfCommit.TranscriptBridge.Terminal.Writer
open TranscriptBuffer
open AdaptiveVerifierQuery (Query)
open StackProgramUnary (ones)
open StackProgramCompose (Outputs)
open UniformWordMachine (Machine)
open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin (digits number plus size)
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmPair (pack)
open WordAlgorithmMul (times)
set_option maxHeartbeats 510000
set_option backward.isDefEq.respectTransparency false

variable (W : Writer) (H : Processor)

def accumulate (B : ℕ) (a : Register B) (qs : List Query) :=
  qs.foldl (fun b q => W.step B B q.encode b) a

/-- On final queries that fit, the writer produces exactly the result of
feeding their event lists to the online buffer in order. -/
theorem accumulate_eq {B : ℕ} {qs : List Query} (a : Register B)
    (good : ∀ q ∈ qs, Final q ∧ q.encode.length ≤ B) :
    W.accumulate B a qs = feed (update B) a (qs.flatMap read) := by
  induction qs generalizing a with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨hdr,tail⟩ := List.forall_mem_cons.mp good
    change W.accumulate B (W.step B B q.encode a) qs = _
    rw [ih _ tail,W.step_final hdr.1 hdr.2,List.flatMap_cons,feed_append]

def perPacket (B : ℕ) :=
  7*Terminal.width B B + 4*W.generator.fuel (Terminal.width B B)

/-- Allow up to `B` terminal packets at the worst-case cost per packet,
plus initialization and readout of the transcript buffer. -/
def budget (B : ℕ) := B * W.perPacket B + H.budget B

def total (B : ℕ) (qs : List Query) :=
  (qs.map fun q => W.charge B B q.encode).sum + H.total B (qs.flatMap read)

/-- Each final query contributes at least one event. A bound on the
encoded transcript therefore also bounds the number of writer calls. -/
theorem total_le {B : ℕ} {qs : List Query} (good : ∀ q ∈ qs, Final q ∧ q.encode.length ≤ B)
    (fit : (encode (qs.flatMap read)).length ≤ B) : W.total H B qs ≤ W.budget H B := by
  apply Nat.add_le_add _ (H.total_le fit)
  have sum : (qs.map fun q => W.charge B B q.encode).sum ≤
      (qs.flatMap read).length * W.perPacket B := by
    clear fit
    induction qs with
    | nil => simp
    | cons q qs ih =>
      obtain ⟨hdr,tail⟩ := List.forall_mem_cons.mp good
      rw [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,Nat.add_mul]
      have pos := List.length_pos_iff.mpr (read_ne_nil q hdr.1)
      apply Nat.add_le_add _ (ih tail)
      exact (W.charge_bound hdr.2 B).trans (Nat.le_mul_of_pos_left _ pos)
  exact sum.trans (Nat.mul_le_mul_right _ ((count_le _).trans fit))

theorem recovered {B : ℕ} {qs : List Query}
    (good : ∀ q ∈ qs, Final q ∧ q.encode.length ≤ B)
    (fit : (encode (qs.flatMap read)).length ≤ B) :
    H.readAll B (W.accumulate B (TranscriptBuffer.start B) qs) = some (qs.flatMap read) ∧
      W.total H B qs ≤ W.budget H B := by
  refine ⟨?_,W.total_le H good fit⟩
  rw [W.accumulate_eq _ good,← H.execute_eq]
  exact (H.readAll_iff B _ _).mpr ⟨fit,rfl⟩

theorem polynomial : Poly id (W.budget H) := by
  have b := self (id : ℕ → ℕ)
  have n : Poly id (fun B => Terminal.width B B) :=
    (((const id 2).mul b).add b).add (const id 4)
  have c : Poly id W.perPacket :=
    ((const id 7).mul n).add ((const id 4).mul (n.fuel W.generator))
  exact (b.mul c).add H.budget_poly

variable (c k : ℕ)

/-- On unary public size, emit both the buffer capacity and the writer's
NAND layout for that capacity. -/
def Generates (M : Machine) : Prop :=
  ∀ s, let B := TranscriptBuffer.width c k s
       Outputs M s (ones s)
         (pack B (W.layout (Terminal.width B B)).encode)

theorem generate : ∃ M, W.Generates c k M := by
  let b := TranscriptBuffer.width c k
  let n := fun s => Terminal.width (b s) (b s)
  have F : Fits (id : ℕ → ℕ) (digits id) := WordAlgorithmJoin.fit.mpr (self _)
  have B : Computes id (digits id) (digits b) := WordAlgorithmMul.fuel F (identity _ _) c k
  have N : Computes id (digits id) (digits n) :=
    plus F (plus F (times F (number F 2) B) B) (number F 4)
  have emitted : Computes id (digits id) (fun t => (W.layout t).encode) :=
    WordAlgorithmInvoke.computes W.generator F (self _) W.emits
  have code := N.seq ((emitted.restrict n).raise (size F N))
  have g := WordAlgorithmPair.mk F B code
  exact WordAlgorithmRelease.machine g (fits_of_computes g F)

theorem cost (M N : Machine) :
    Poly id (fun s => M.fuel s + N.fuel s + W.budget H (TranscriptBuffer.width c k s)) :=
  (((self id).fuel M).add ((self id).fuel N)).add
    ((W.polynomial H).compose (show Poly id (TranscriptBuffer.width c k) from
      ⟨c,k,fun _ => le_rfl⟩))

end OwfCommit.TranscriptBridge.Terminal.Writer
