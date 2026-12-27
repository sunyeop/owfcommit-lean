import OwfCommit.Circuits.Printing.Window
import OwfCommit.Circuits.Printing.Bridge

/-!
# A single preprinted circuit reused at every turn

The quantum circuit is indexed by the security parameter through a
fixed public input capacity. A TM0 observes the suffix, another handles
purely classical calls. The inspection window is fixed before execution.
A request filling the window is presented to the observer with a blank
measurement field. This agrees with a finite tape read that cannot
inspect the outcome appended after such a request.
-/
namespace OwfCommit.PrintedCircuit.Static.Window

open AdaptiveSender (Input input limit)
open UniformTuringMachine (Polynomial)
open CircuitStandard (Width width_iff)
open CircuitInverter (sized_iff)
open WordAlgorithmCalc (Computes)
open WordAlgorithmJoin (digits)
open WordAlgorithmGrowth (Poly)
open FreshAncilla (Simple)
open CircuitDefer (blank)
open CircuitFeedforward (poly_iff)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
set_option maxRecDepth 2900

/--
One reusable circuit for a private register of width `q n` and a bounded
classical query. The `out` reader consumes a measurement record. The
`early` reader handles calls that require only classical data.
-/
structure Box (q : ℕ → ℕ) where
  coefficient : ℕ
  degree : ℕ
  width : Width q
  circuit : Family
  uniform : circuit.Uniform
  room : ∀ x : Input coefficient degree, q x.n ≤ circuit.data (word x).length
  out : ∀ x : Input coefficient degree, Bits (circuit.extra (word x).length (q x.n)) → Message
  reader : Readable circuit Input.n word (fun x => q x.n) out
  early : ℕ → Message → Message
  classical : Polynomial (Input.n (c := coefficient) (k := degree)) input
    (fun x => early x.n x.w)

namespace Box

variable {q : ℕ → ℕ} (B : Box q)

abbrev Domain := Input B.coefficient B.degree
def window := limit B.coefficient B.degree
def count := capacity B.coefficient B.degree

/-- Keep the prefix that fits the public input window at parameter `n`. -/
def clip (n : ℕ) (w : Message) : B.Domain :=
  ⟨n,w.take (B.window n),List.length_take_le ..⟩

def slots (n : ℕ) := B.circuit.extra (B.count n) (q n)
def extra (x : B.Domain) := B.circuit.extra (word x).length (q x.n)

theorem slots_eq (x : B.Domain) : B.slots x.n = B.extra x := by
  rw [extra,length]
  rfl

def first (n : ℕ) (w : Message) := B.early n (B.clip n w).w

/--
When the query fills the inspection window, a finite reader cannot reach
any appended measurement bits. Give the reader a blank record in exactly
that case.
-/
def answer (x : B.Domain) (h : Bits (B.extra x)) :=
  B.out x (if x.w.length < B.window x.n then h else blank _)

theorem data :
    Computes (Input.n (c := B.coefficient) (k := B.degree)) word
      (digits fun x => q x.n) :=
  (word_n _ _).seq (((sized_iff q).mp ((width_iff q).mp B.width)).restrict Input.n)

theorem extra_code :
    Computes (Input.n (c := B.coefficient) (k := B.degree)) word (digits B.extra) :=
  space B.uniform (word_fits _ _) B.data

theorem slots_code : Computes id (digits id) (digits B.slots) := by
  obtain ⟨D,A⟩ := B.circuit.fields B.uniform
  have F := WordAlgorithmJoin.fit.mpr (WordAlgorithmGrowth.self (id : ℕ → ℕ))
  have L := size B.coefficient B.degree
  have h := capacity_poly B.coefficient B.degree
  have P := (sized_iff q).mp ((width_iff q).mp B.width)
  exact WordAlgorithmJoin.plus F (WordAlgorithmSub.minus F
    (L.seq ((D.restrict B.count).raise h)) P)
      (WordAlgorithmJoin.plus F L (L.seq ((A.restrict B.count).raise h)))

theorem slots_poly : Poly id B.slots :=
  WordAlgorithmJoin.size (WordAlgorithmJoin.fit.mpr (WordAlgorithmGrowth.self id)) B.slots_code

def call (x : B.Domain) : Simple (q x.n) :=
  ⟨B.extra x,(columns B.room B.out B.uniform (word_fits _ _) B.data).choose x,B.out x⟩

theorem program :
    CircuitDefer.Uniform (Input.n (c := B.coefficient) (k := B.degree)) word
      (fun x => (B.call x).body) :=
  (columns B.room B.out B.uniform (word_fits _ _) B.data).choose_spec.1

theorem column (x : B.Domain) (i : Fin (2^B.extra x)) :
    (B.call x).column i = B.circuit.K (word x).get (B.room x) i :=
  (columns B.room B.out B.uniform (word_fits _ _) B.data).choose_spec.2 x i

end Box
end
end OwfCommit.PrintedCircuit.Static.Window
