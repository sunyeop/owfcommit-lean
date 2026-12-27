import OwfCommit.Circuits.Printing.Form
import OwfCommit.Circuits.Printing.Complete

/-!
# Length-uniform verifiers with a basis input and measured suffix

A verifier specifies its native gate lists, its active public domain,
and a uniform classical observer. No translation to the adaptive model
is supplied by the verifier. The conclusion constructs that translation
once, before the protocol, private state or graph is chosen.
-/
namespace OwfCommit.PrintedCircuit.Static

open ClassicalInteraction ProverInstruments
open AdaptiveVerifier (Active Input input fits dimension transport)
open CircuitContinuation (After follow idle)
open AdaptiveVerifierQuery (Query)
open UniformTuringMachine (Polynomial)
open FreshAncilla (Simple results Generated)
open VerifierInputWalk (Steps)
open FiniteGateSet (basis)
open SharedOpening (decodeReport)
open WordAlgorithmCalc (Computes identity)
open WordAlgorithmJoin (digits)
open TranscriptCircuit (Subject Simulator)
open TranscriptBuffer (Processor)
open UniformDirectedCompiler (Compiler)
open CircuitFeedforward (poly_iff)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 330000
set_option maxRecDepth 2900

/--
A polynomial request guard, an input format, a uniform circuit family and
a classical reader for the measured suffix. The circuit's data register
must hold the private input on every active request.
-/
structure Verifier where
  coefficient : ℕ
  degree : ℕ
  form : Form := .direct
  circuit : Family
  uniform : circuit.Uniform
  fitsData : ∀ x : Input coefficient degree, AdaptiveVerifier.width x ≤ circuit.data (form.word x).length
  out : ∀ x : Input coefficient degree, Bits (circuit.extra (form.word x).length (AdaptiveVerifier.width x)) → Message
  reader : Readable circuit AdaptiveVerifier.size form.word AdaptiveVerifier.width out

namespace Verifier
variable (V : Verifier)

abbrev Domain := Input V.coefficient V.degree

structure Matches (A : FreshAncilla.Family) : Prop where
  legal : ∀ x : V.Domain, ∃ L : Action Message (2^AdaptiveVerifier.width x), A.act x.val = transport (dimension x) L ∧
    ∀ {t} (K : After (2^AdaptiveVerifier.width x) t) ρ,
      V.circuit.followAll (V.form.word x) (V.fitsData x) (V.out x) K ρ = follow L K ρ
  other : ∀ q : Query, ¬ Active V.coefficient V.degree q → A.act q = idle q.round.d

def width (x : V.Domain) := AdaptiveVerifier.width x
def extra (x : V.Domain) := V.circuit.extra (V.form.word x).length (V.width x)
abbrev Outcome (x : V.Domain) := Fin (2^V.extra x * 2^0)

def row (x : V.Domain) (i : V.Outcome x) : Operator (2^V.width x) :=
  V.circuit.K (V.form.word x).get (V.fitsData x) (results (V.extra x) 0 i).1

def label (x : V.Domain) (i : V.Outcome x) : Bits (V.extra x) :=
  (basis _).symm (results (V.extra x) 0 i).1

theorem prepare :
    ∃ w : ∀ x : V.Domain, Steps (V.width x + V.extra x),
      Generated AdaptiveVerifier.size input (fun x =>
        (⟨_,w x,V.out x⟩ : Simple (V.width x)).body) V.out ∧
      ∀ x b, (⟨_,w x,V.out x⟩ : Simple (V.width x)).column b =
        V.circuit.K (V.form.word x).get (V.fitsData x) b := by
  have I := V.form.fits V.coefficient V.degree
  have P := (poly_iff I).mp (V.form.width _ _)
  obtain ⟨w,U,G⟩ := columns V.fitsData V.out V.uniform I P
  refine ⟨w,(V.form.recode _ _).1.generated ?_,G⟩
  exact ⟨(CircuitFeedforward.encode_iff I).mpr U,V.reader⟩

def body (x : V.Domain) : Simple (V.width x) := ⟨V.extra x,V.prepare.choose x,V.out x⟩

def adaptive : FreshAncilla.Family where
  coefficient := V.coefficient
  degree := V.degree
  work := V.extra
  records _ := 0
  program x := (V.body x).body
  valid x := (V.body x).valid
  output := V.out
  generated := V.prepare.choose_spec.1

theorem row_eq (x : V.Domain) (i : V.Outcome x) :
    V.row x i = FreshAncilla.slice (V.body x).body
      (results (V.extra x) 0 i).1 (results (V.extra x) 0 i).2 := by
  rw [FreshAncilla.slice,Simple.path_body]
  exact (V.prepare.choose_spec.2 x _).symm

theorem label_eq (x : V.Domain) (i : V.Outcome x) :
    V.label x i =
      FreshAncilla.bits (results (V.extra x) 0 i).1 (results (V.extra x) 0 i).2 := by
  funext j
  exact (Fin.append_left _ _ j).symm

def sample (x : V.Domain) : Action Message (2^V.width x) where
  outcomes := 2^V.extra x * 2^0
  instrument := {
    rank := fun _ => 1
    kraus := fun i _ => V.row x i
    complete := by
      simp only [Finset.univ_unique,Finset.sum_singleton,row_eq]
      exact FreshAncilla.complete_results (V.body x).body (V.body x).valid }
  report := fun i => decodeReport (V.out x (V.label x i))

theorem sample_eq (x : V.Domain) : V.sample x = V.adaptive.measured x := by
  simp only [sample,row_eq,label_eq]
  rfl

def act (q : Query) : Action Message q.round.d :=
  if h : Active V.coefficient V.degree q then transport h.2 (V.sample ⟨q,h⟩)
  else idle q.round.d

theorem act_eq : V.act = V.adaptive.act := by
  funext q
  simp only [act,sample_eq]
  rfl

def port : CircuitContinuation.Verifier where
  cap := V.adaptive.cap
  act := V.act
  bound := by rw [V.act_eq]; exact V.adaptive.verifier.bound

theorem port_eq : V.port = V.adaptive.verifier := by
  simp only [port,V.act_eq]
  rfl

theorem agrees : V.Matches V.adaptive := by
  refine ⟨fun x => ⟨(V.body x).run,V.adaptive.active x,?_⟩,?_⟩
  · intro t K ρ
    rw [Simple.follow_run]
    apply Finset.sum_congr rfl
    intro b _
    have e : (V.body x).column b = V.circuit.K (V.form.word x).get (V.fitsData x) b :=
      V.prepare.choose_spec.2 x b
    rw [Simple.branch,← e]
    rfl
  · intro q bad
    exact dite_eq_right bad

/--
Construct a matching adaptive verifier before choosing the protocol,
graph, private state or reference system.
-/
theorem install : ∃ A : FreshAncilla.Family, V.Matches A := ⟨V.adaptive,V.agrees⟩

/--
Use a matching adaptive verifier to obtain one complete simulator
implementation for the given circuit verifier.
-/
theorem simulator {R} (D : Compiler R) {H : Processor} {S : Simulator H}
    {P : BitProtocol}
    (sec : Printed D S P) :
    ∃ A : FreshAncilla.Family, V.Matches A ∧
      ∃ (W : Writer) (C : Control W) (M : Machine), Complete D S (.fresh A) P W C M := by
  obtain ⟨A,h⟩ := V.install
  exact ⟨A,h,sec (.fresh A)⟩

end Verifier
end
end OwfCommit.PrintedCircuit.Static
