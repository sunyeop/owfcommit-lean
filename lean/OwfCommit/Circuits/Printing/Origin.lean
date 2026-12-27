import OwfCommit.Circuits.Printing.Hardware
import OwfCommit.Circuits.Ancillas.SourceInstall
import OwfCommit.Circuits.Ancillas.SourceNative

/-!
# Statement sampling by a length-uniform basis-input circuit

The source names only a circuit family, a private width printer and
a classical observer. Its support condition is the physical Born
probability of each measured suffix. It does not require a promise
about the range of the observer on zero-probability outcomes.
-/
namespace OwfCommit.PrintedCircuit.Static

open ArgumentReduction RelationExecution ClassicalInteraction Matrix
open CircuitAdaptiveSource (request fits)
open CircuitFreshSource (Source)
open CircuitStandard (Width width_iff)
open CircuitInverter (sized_iff)
open CircuitFeedforward (encode_iff)
open FreshAncilla (Simple results bits)
open CircuitDefer (blank)
open FiniteGateSet (basis)
open WordAlgorithmCalc (Computes)
open WordAlgorithmJoin (digits)
open VerifierInputWalk (Steps)
open SharedOpening (blankState)
open scoped ENNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
set_option maxRecDepth 2900

/--
A private width, a uniform preparation circuit and a polynomial-time
reader. Measuring the suffix jointly determines the public statement and
the posterior state of the retained prefix.
-/
structure Origin where
  data : ℕ → ℕ
  data_width : Width data
  circuit : Family
  uniform : circuit.Uniform
  fitsData : ∀ n, data n ≤ circuit.data (request n).length
  out : ∀ n, Bits (circuit.extra (request n).length (data n)) → Message
  reader : Readable circuit id request data out

namespace Origin
variable (A : Origin)

def width (n : ℕ) := A.circuit.extra (request n).length (A.data n)
abbrev Outcome (n : ℕ) := Fin (2^A.width n)

def statement (n : ℕ) (b : A.Outcome n) := A.out n ((basis _).symm b)

def density (n : ℕ) (b : A.Outcome n) : Operator (2^A.data n) :=
  let K := A.circuit.K (request n).get (A.fitsData n) b
  K * (blankState 0).density * Kᴴ

def mass (n : ℕ) (b : A.Outcome n) : ℝ≥0∞ :=
  ENNReal.ofReal (A.density n b).trace.re

/--
Require a false statement for each measured suffix with positive Born
probability. The reader is unrestricted on impossible outcomes.
-/
def FalseOnly (R : Relation) : Prop :=
  ∀ n b, A.mass n b ≠ 0 → ¬ HasWitness R (A.statement n b)

theorem prepare :
    ∃ w : ∀ n, Steps (A.data n + A.width n),
      CircuitDefer.Uniform id request (fun n => (⟨_,w n,A.out n⟩ : Simple (A.data n)).body) ∧
      ∀ n b, (⟨_,w n,A.out n⟩ : Simple (A.data n)).column b =
        A.circuit.K (request n).get (A.fitsData n) b := by
  have P : Computes id request (digits A.data) :=
    Source.request_size.seq ((sized_iff _).mp ((width_iff _).mp A.data_width))
  exact columns A.fitsData A.out A.uniform fits P

def call (n : ℕ) : Simple (A.data n) := ⟨A.width n,A.prepare.choose n,A.out n⟩

def install : Source where
  data := A.data
  data_width := A.data_width
  work := A.width
  records _ := 0
  operations n := (A.call n).body
  valid n := (A.call n).valid
  out := A.out
  generated := ⟨(encode_iff fits).mpr A.prepare.choose_spec.1,A.reader⟩

def index (n : ℕ) : A.Outcome n ≃ A.install.Outcome n := (A.call n).outcome

theorem read (n : ℕ) (b : A.Outcome n) :
    A.install.statement n (A.index n b) = A.statement n b := by
  change A.out n (bits (w := A.width n) (s := 0) (results (A.width n) 0 ((results (A.width n) 0).symm
    (b,blank 0))).1 (results (A.width n) 0 ((results (A.width n) 0).symm (b,blank 0))).2) = _
  rw [Equiv.apply_symm_apply]
  apply congrArg (A.out n)
  funext i
  exact Fin.append_left _ _ i

theorem initial (n : ℕ) (b : A.Outcome n) :
    A.density n b =
      ∑ j, (A.install.measure n).instrument.kraus (A.index n b) j * (blankState 0).density *
        ((A.install.measure n).instrument.kraus (A.index n b) j)ᴴ := by
  suffices p : A.density n b = ∑ j : Fin 1, (A.call n).run.instrument.kraus ((A.call n).outcome b) j *
    (blankState 0).density * ((A.call n).run.instrument.kraus ((A.call n).outcome b) j)ᴴ from p
  have e : (A.call n).column b = A.circuit.K (request n).get (A.fitsData n) b :=
    A.prepare.choose_spec.2 n b
  simp only [Simple.kraus,e,Finset.univ_unique,Finset.sum_singleton,density]

theorem weight (n : ℕ) (b : A.Outcome n) :
    A.mass n b = A.install.law n (A.index n b) := by
  rw [mass,initial,Source.law,SourceStopExecution.Quantum.law_apply]

/--
For each outcome, the unnormalized branch density equals its probability
times the posterior density after installation.
-/
theorem retained (n : ℕ) (b : A.Outcome n) :
    A.density n b = (A.mass n b).toReal • (A.install.posterior n (A.index n b)).density := by
  rw [initial,weight,Source.law,Source.posterior,SourceStopExecution.Quantum.posterior_weight]

/--
Installing the circuit as an adaptive source preserves and reflects
support on false statements.
-/
theorem false_iff (R : Relation) :
    A.FalseOnly R ↔ A.install.FalseOnly R := by
  constructor
  · intro f n i h
    obtain ⟨b,rfl⟩ := (A.index n).surjective i
    rw [read]
    exact f n b (by rw [weight]; exact h)
  · intro f n b h
    rw [← read]
    exact f n (A.index n b) (by rw [weight] at h; exact h)

end Origin
end
end OwfCommit.PrintedCircuit.Static
