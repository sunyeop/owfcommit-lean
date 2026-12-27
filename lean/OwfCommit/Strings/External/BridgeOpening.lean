import OwfCommit.Strings.Model
import OwfCommit.Machines.WordAlgorithms.Total
import OwfCommit.Machines.WordAlgorithms.Equal

/-!
# Extending a sender's opening procedure to all positions

Initially the procedure specifies outputs only at positions below `m n`.
Extract two clocked transducers for framed opening queries, one for the
bit and one for the witness. Running them to their time limits defines
answers at all positions without testing membership in the original
domain. The same transducers then serve every length schedule.
-/
namespace OwfCommit.LengthBridge

open StringCommitment (Sender Uniform Request)
open TerminalCircuitArm (Coord desc)
open UniformWordMachine (Machine)
open StackProgramCode (Word)
open StackProgramUnary (ones)
open StackProgramCompose (Outputs)
open WordAlgorithmTrace (record)
open WordAlgorithmCalc (Fits Computes identity)
open WordAlgorithmGrowth (self)
open WordAlgorithmJoin (digits)
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmRelease (literal machine)
open WordAlgorithmScan (wrap project)
open GateArithmeticPacket (cat)
open HonestImplementationBits (len)
open GraphWire (frame)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 2000

variable {m : ℕ → ℕ} (A : Sender m)

/-- A response indexed by all natural numbers. -/
abbrev Response := ∀ n, Transcript → Message → Coord (A.width n) → ℕ → Bool × Message

/-- Use the total response on indices below `g n`. The send and report
operations, memory, preparation, readout and acceptance test are unchanged. -/
def resize (response : Response A) (g : ℕ → ℕ) : Sender g where
  width := A.width
  cap := A.cap
  send := A.send
  report := A.report
  prepare := A.prepare
  read := A.read
  opening n t c i j := response n t c i j.val
  accept := A.accept

/-- The response returns the original bit and witness at every valid index,
for every history, control word and basis coordinate. -/
def Agrees (response : Response A) : Prop :=
  ∀ n t c i (j : Fin (m n)), response n t c i j.val = A.opening n t c i j

private def query (n : ℕ) (t : Transcript) (c : Message) {p : ℕ} (i : Coord p) (j : ℕ) : Word :=
  frame (ones n) ++ (frame (record t) ++ (frame c ++ (frame (desc i) ++ ones j)))

private structure Valid where
  n : ℕ
  t : Transcript
  c : Message
  i : Coord (A.width n)
  j : Fin (m n)

variable {A}

private def bytes (v : Valid A) := query v.n v.t v.c v.i v.j.val

private def word (M : Machine) (w : Word) := WordAlgorithmTotal.output (M.run w.length w)

private theorem word_eq {M : Machine} {w z : Word} (h : Outputs M w.length w z) :
    word M w = z := by
  obtain ⟨a, ok, out⟩ := h
  rw [word, ok, WordAlgorithmTotal.output, Option.map_some, Option.getD_some, out]

private theorem extract (a : Uniform A) :
    ∃ B W : Machine, ∀ v : Valid A,
      word B (bytes v) = [(A.opening v.n v.t v.c v.i v.j).1] ∧
      word W (bytes v) = (A.opening v.n v.t v.c v.i v.j).2 := by
  let r := fun v : Valid A => (bytes v).length
  have room : Fits r bytes := self r
  have source := identity r (bytes (A := A))
  unfold bytes query at source
  obtain ⟨N, f₁⟩ := project room source
  obtain ⟨T, f₂⟩ := project room f₁
  obtain ⟨C, f₃⟩ := project room f₂
  obtain ⟨I, J⟩ := project room f₃
  have request : Request r bytes Valid.n Valid.t Valid.c := ⟨room, N, T, C⟩
  obtain ⟨bit, witness⟩ := a.opening Valid.i Valid.j request I J
  obtain ⟨B, bitRun⟩ := machine bit (fits_of_computes bit room)
  obtain ⟨W, witRun⟩ := machine witness (fits_of_computes witness room)
  exact ⟨B, W, fun v => ⟨word_eq (bitRun v), word_eq (witRun v)⟩⟩

private def answer (B W : Machine) : Response A := fun n t c i j =>
  let w := query n t c i j
  (decide (word B w = [true]), word W w)

private theorem uniformAnswer (a : Uniform A) (B W : Machine) (g : ℕ → ℕ) :
    Uniform (resize A (answer B W) g) := by
  refine ⟨a.width, a.cap, a.env, a.steps, a.length, a.send, a.report, a.prepare, a.read, ?_, a.accept⟩
  intro X r n u c t i j request I J
  have F := request.fit
  have packet : Computes r u (fun x => query (n x) (t x) (c x) (i x) (j x).val) :=
    cat F (wrap F request.security)
      (cat F (wrap F request.trace) (cat F (wrap F request.control) (cat F (wrap F I) J)))
  have Bit := (WordAlgorithmTotal.machine F B packet (len F packet)).2.1
  have Witness := (WordAlgorithmTotal.machine F W packet (len F packet)).2.1
  exact ⟨WordAlgorithmEqual.words F Bit (literal F [true]), Witness⟩

/-- One total extension agrees on every valid opening query and satisfies
the uniformity conditions for every length function g, without assuming
generation or even a size bound for either m or g. -/
theorem extend_sender (a : Uniform A) :
    ∃ response : Response A, Agrees A response ∧ ∀ g, Uniform (resize A response g) := by
  obtain ⟨B, W, valid⟩ := extract a
  refine ⟨answer B W, ?_, uniformAnswer a B W⟩
  intro n t c i j
  obtain ⟨bit, witness⟩ := valid ⟨n, t, c, i, j⟩
  change word B (query n t c i j.val) = [(A.opening n t c i j).1] at bit
  change word W (query n t c i j.val) = (A.opening n t c i j).2 at witness
  simp [answer, bit, witness]

end
end OwfCommit.LengthBridge
