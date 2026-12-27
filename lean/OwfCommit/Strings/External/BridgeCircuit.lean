import OwfCommit.Strings.External.BridgeSecurity
import OwfCommit.Circuits.Honest.HonestStrings
import OwfCommit.Circuits.GateLists.BooleanLayout

/-!
# Uniform NAND replay for an externally supplied string length

The first field gives the number of bit commitments in unary, terminated
by zero. The remaining input contains the security parameter and framed
trials with both parties' random tapes. The layout generator sees only the
total input width.

This circuit replays an entire batch from its tapes. It returns every
exchange in order, the openings and their individual decisions, and the
joint decision. Interactive send and reply calls are accounted for
separately.
-/
namespace OwfCommit.LengthBridge

open CircuitHonest (Batch trialWidth trial run run_eq run_computable)
open CircuitBoolean (Direct Layout)
open WordAlgorithmCalc (Computes Fits)
open WordAlgorithmGrowth (Poly self const)
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmJoin (digits number plus)
open WordAlgorithmMul (times)
open WordAlgorithmPair (pack pair pack_len head tail)
open WordAlgorithmFields (fields)
open WordAlgorithmLoop (Range)
open GateArithmeticTable (room index)
open GateArithmeticPacket (cat)
open UniformWordMachine (Machine)
open StackProgramUnary (ones)
open StackProgramCompose (Outputs)
open HonestImplementationTiming (Protocol)
open StringCommitment (Generated Correct)
open ProtocolConstructionEndpoint (protocol)
open LengthNormalization (Secure)

set_option maxHeartbeats 850000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency false

variable {P : BitProtocol} {m L : ℕ → ℕ}

/-- The length is an input field even when it happens to be generated. -/
def publicInput (z : Batch P m) : Message := pack (m z.n) z.input

/-- For fixed n and l the width is independent of every message and coin bit. -/
def publicWidth (P : BitProtocol) (n l : ℕ) :=
  l + (n + (l * (2 * trialWidth P n + 1) + 1) + 1)

theorem publicInput_length (z : Batch P m) :
    (publicInput z).length = publicWidth P z.n (m z.n) := by
  rw [publicInput, pack_len, z.input_length]
  rfl

private abbrev Instance (P : BitProtocol) := Σ l : ℕ, Batch P (fun _ => l)

/-- Read the loop count directly. The typed domain ranges over all lengths
at once, so extraction below gives a single transducer. -/
private theorem replay (E : Protocol P) (H : Generated P.rounds) :
    Computes (fun x : Instance P => (publicInput x.2).length)
      (fun x => publicInput x.2) (fun x => x.2.output) := by
  let r := fun x : Instance P => (publicInput x.2).length
  let n := fun x : Instance P => x.2.n
  let count := fun x : Instance P => x.1
  let data := fun x : Instance P => fields fun i => (x.2.atIndex i).input
  have input : Fits r (pair count (pair n data)) := self _
  have L := head input
  have packet := tail input
  have F := packet.seq (tail (fits_of_computes packet input))
  have h := room input L
  have J := index input L
  have V := (tail h).seq (F.restrict (fun i : Range count => i.1))
  have I := WordAlgorithmRecords.get (n := fun i : Range count => count i.1)
    (v := fun i j => (i.1.2.atIndex j).input) (i := fun i => i.2) h V J
  obtain ⟨Y, B⟩ := trial E H h (fun i => i.1.2.atIndex i.2) I
  have A := WordAlgorithmRecords.build (n := count)
    (v := fun (x : Instance P) i => (x.2.atIndex i).output) input L Y
  have C := WordAlgorithmGather.every (n := count)
    (b := fun (x : Instance P) i => (x.2.atIndex i).accepted) input L B
  exact cat input A (C.output fun x => congrArg (fun b => [b]) x.2.all_eq)

/-- A total word function implemented by a single direct NAND generator.
The specification on valid inputs holds for every schedule m, without
giving the generator a description of m or a polynomial envelope. -/
theorem public_direct (E : Protocol P) (H : Generated P.rounds) :
    ∃ F : Message → Message, Direct F ∧
      ∀ m (z : Batch P m), F (publicInput z) = z.output := by
  have c := replay E H
  obtain ⟨M, ok⟩ := WordAlgorithmRelease.machine c (fits_of_computes c (self _))
  refine ⟨run M, (CircuitBoolean.of_computes (run_computable M)).direct, ?_⟩
  intro m z
  let x : Instance P := ⟨m z.n, z.n, z.bits, z.sender, z.receiver⟩
  exact run_eq M (ok x) le_rfl

/-- Retain the specific writer and layouts so the wire bound and equality
refer to exactly the same family. -/
structure BatchNetwork (P : BitProtocol) where
  layout : ∀ k, Layout k
  writer : Machine
  writes : ∀ k, Outputs writer k (ones k) (layout k).encode
  replay : ∀ m (z : Batch P m),
    CircuitNP.decode ((layout (publicWidth P z.n (m z.n))).run (publicInput z)) = z.output

namespace BatchNetwork

theorem build (E : Protocol P) (H : Generated P.rounds) : Nonempty (BatchNetwork P) := by
  obtain ⟨F, ⟨A, M, emits, correct⟩, exactRun⟩ := public_direct E H
  refine ⟨⟨A, M, emits, fun m z => ?_⟩⟩
  rw [← publicInput_length z, correct, exactRun]

variable (A : BatchNetwork P)

/-- The very same layout can also be generated before receiving any
trials. Its two public inputs are the supplied length and the security
parameter, in unary, separated by a zero. -/
theorem generate (S : CircuitHonest.Schedule P) :
    ∃ G : Machine, ∀ n l, Outputs G (l + (n+1)) (pack l (ones n))
      (A.layout (publicWidth P n l)).encode := by
  let size := fun x : ℕ × ℕ => x.2 + (x.1 + 1)
  let w := fun x : ℕ × ℕ => publicWidth P x.1 x.2
  have F : Fits size (pair Prod.snd (digits Prod.fst)) := by
    apply (self size).mono
    intro x
    simp [pair, size]
  have L := head F
  have N := tail F
  have W := CircuitHonest.generated F N S.trial
  have inner := plus F (times F (number F 2) W) (number F 1)
  have B := plus F (times F L inner) (number F 1)
  have C : Computes size (pair Prod.snd (digits Prod.fst)) (digits w) :=
    plus F L (plus F (plus F N B) (number F 1))
  obtain ⟨M, width⟩ := WordAlgorithmRelease.machine C (fits_of_computes C F)
  obtain ⟨G, write⟩ := StackProgramCompose.compose M A.writer
  refine ⟨G, fun n l => write (width (n, l)) ?_⟩
  rw [WordAlgorithmJoin.digits_length]
  exact A.writes _

/-- Arbitrary supplied length, message bits and independent tape slots.
In particular the zero-position input returns just the true decision. -/
theorem fixed_tapes (n l : ℕ) (b : Bits l) (s : Fin l → Bits (P.senderCoins n))
    (r : Fin l → Bits (P.receiverCoins n)) :
    let z : Batch P (fun _ => l) := ⟨n, b, s, r⟩
    CircuitNP.decode ((A.layout (publicWidth P n l)).run (pack l z.input)) = z.output :=
  A.replay (fun _ => l) ⟨n, b, s, r⟩

/-- For a batch of length zero, the sole output bit is acceptance. -/
theorem empty (n : ℕ) :
    CircuitNP.decode ((A.layout (publicWidth P n 0)).run (pack 0 (pack n []))) = [true] := by
  let z : Batch P (fun _ => 0) := ⟨n, Fin.elim0, Fin.elim0, Fin.elim0⟩
  have yes : z.accepted = true := by rw [← z.all_eq]; simp
  have h := A.replay _ z
  rw [Batch.output, yes] at h
  exact h

/-- Pointwise correctness preserves the joint distribution with any
retained classical label. Lengths, messages and random tapes may be
correlated in the input distribution. -/
theorem law {X Y : Type} (p : PMF X) (label : X → Y)
    {length : X → ℕ → ℕ} (z : ∀ x, Batch P (length x)) :
    p.map (fun x => (label x, CircuitNP.decode
      ((A.layout (publicInput (z x)).length).run (publicInput (z x))))) =
      p.map (fun x => (label x, (z x).output)) := by
  apply congrArg (fun f : X → Y × Message => p.map f)
  funext x
  rw [publicInput_length (z x), A.replay]

theorem size_le (k : ℕ) :
    (A.layout k).wireCount ≤ (A.layout k).encode.length ∧
      (A.layout k).encode.length ≤ A.writer.fuel k := by
  obtain ⟨a, ran, out⟩ := A.writes k
  have h := A.writer.run_bounds ran
  exact ⟨(A.layout k).size_le, out ▸ h.1.trans h.2⟩

private theorem width_poly (E : Protocol P) (poly : Poly id L) :
    Poly id (fun n => publicWidth P n (L n)) := by
  have W : Poly id (trialWidth P) :=
    (((self id).add ((const id 2).mul E.scale.sender)).add E.scale.receiver).add (const id 3)
  have body := (poly.mul (((const id 2).mul W).add (const id 1))).add (const id 1)
  exact poly.add (((self id).add body).add (const id 1))

/-- One security-parameter bound covers all supplied lengths under L,
including the time for the generator to emit the entire network. -/
theorem budget (E : Protocol P) (poly : Poly id L) :
    ∃ bound : ℕ → ℕ, Poly id bound ∧ ∀ n l, l ≤ L n →
      (A.layout (publicWidth P n l)).wireCount ≤ bound n ∧
      A.writer.fuel (publicWidth P n l) ≤ bound n := by
  refine ⟨_, (width_poly E poly).fuel A.writer, fun n l le => ?_⟩
  have width : publicWidth P n l ≤ publicWidth P n (L n) := by
    unfold publicWidth
    gcongr
  have time := StackProgramCompose.monotone A.writer width
  have h := A.size_le (publicWidth P n l)
  exact ⟨h.1.trans (h.2.trans time), time⟩

end BatchNetwork

/-- Choose the circuit once, before choosing any length bound. The
protocol and all security parameters are unchanged. This conclusion
does not assert binding for arbitrary polynomially bounded schedules. -/
theorem public_lengths_circuit {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f) :
    ∃ A : BatchNetwork (protocol hf), (∀ m, Correct (protocol hf) m) ∧
      ∀ L, Poly id L → PublicLengthCosts (protocol hf) L ∧ UniformHiding (protocol hf) L ∧
        ∃ bound : ℕ → ℕ, Poly id bound ∧ ∀ n l, l ≤ L n →
          (A.layout (publicWidth (protocol hf) n l)).wireCount ≤ bound n ∧
          A.writer.fuel (publicWidth (protocol hf) n l) ≤ bound n := by
  obtain ⟨E⟩ := (FixedExecution.commitment hf).1
  obtain ⟨A⟩ := BatchNetwork.build E (StringCommitment.public_protocol hf).rounds
  refine ⟨A, (public_lengths hf (const id 0)).1, fun L poly => ?_⟩
  obtain ⟨_, costs, hide⟩ := public_lengths hf poly
  exact ⟨costs, hide, A.budget E poly⟩

end OwfCommit.LengthBridge
