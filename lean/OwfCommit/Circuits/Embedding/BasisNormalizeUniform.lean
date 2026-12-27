import OwfCommit.Circuits.Embedding.BasisNormalizeWire

/-!
# Unary generation of the normalized word

Compute the address of each operand by comparisons of public sizes
and substitution of the readout offsets. This pass receives only the
public input used to produce the old gate word.
-/
namespace OwfCommit.CircuitBasis.Normalize

open UniformInverter (Readout)
open UniformWordMachine (Machine)
open WordAlgorithmCalc (Fits Computes identity)
open WordAlgorithmJoin (digits number plus)
open WordAlgorithmSub (minus)
open WordAlgorithmPredicate (Checks iteWord natLt natEq transfer)
open WordAlgorithmTable (Given)
open GateArithmeticTable (room index lift)
open CircuitInverter (Sized sized_iff fits_computed)
open StackProgramUnary (ones)
open StackProgramCompose (Outputs)
open CircuitWiring (rename)
open VerifierInputWalk (Steps)
open VerifierInputList (Commands)
open GateStream (rawStep)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

section General
variable (R : Readout) {X : Type} {r n q i s : X → ℕ} {u : X → Message}

theorem address_computed (F : Fits r u) (N : Computes r u (digits n))
    (Q : Computes r u (digits q)) (I : Computes r u (digits i)) :
    Computes r u (digits fun x => address R (n x) (q x) (i x)) := by
  have first := number F R.first
  have inRange : Checks r u (fun x => R.first ≤ i x ∧ i x < R.first+n x) := by
    apply transfer (WordAlgorithmPredicate.and F
      (WordAlgorithmPredicate.not F (natLt F I first)) (natLt F I (plus F first N)))
    intro x
    omega
  have one := number F 1
  have old := plus F (plus F N one) I
  have field := iteWord F inRange (plus F one (minus F I first)) old
  have selected := iteWord F (natEq F I (number F R.flag)) (number F 0) field
  apply (iteWord F (fits_computed R F N Q) selected old).output
  intro x
  simp only [address,digits]
  split_ifs <;> rfl

theorem route_given (F : Fits r u) (N : Computes r u (digits n))
    (Q : Computes r u (digits q)) (S : Computes r u (digits s)) :
    Given r u (fun x => q x + s x) (fun x j => ones (route R (n x) (q x) (s x) j).val) := by
  have count := plus F Q S
  exact address_computed R (room F count) (lift F count N) (lift F count Q) (index F count)

theorem route_commands (w : ∀ x, Steps (q x + s x))
    (F : Fits r u) (N : Computes r u (digits n))
    (Q : Computes r u (digits q)) (S : Computes r u (digits s))
    (W : Commands r u (fun x => (w x).map rawStep)) :
    Commands r u (fun x => (rename (route R (n x) (q x) (s x)) (w x)).map rawStep) :=
  CircuitWiringCommands.commands (fun x => route R (n x) (q x) (s x)) w F
    (plus F Q S) (plus F (plus F (plus F N (number F 1)) Q) S) (route_given R F N Q S) W

end General

variable {d : ℕ → ℕ} (B : Family d)

def routed (n : ℕ) : Steps (n+1+B.data n + (ports d B.reserve n + B.ancilla n)) :=
  rename (route B.readout n (B.data n) (ports d B.reserve n + B.ancilla n)) (B.word n)

theorem assemble :
    ∃ M : Machine, ∀ n, Outputs M n (ones n)
      (describe (d n) (B.reserve n) (n+1+B.data n) (B.ancilla n) (routed B n)) := by
  obtain ⟨D,C,Q,A,W⟩ := B.fields
  have N := identity (id : ℕ → ℕ) (digits id)
  have total : Sized (fun n : ℕ => n+1+B.data n) := (sized_iff _).mpr
    (plus publicFits (plus publicFits N (number publicFits 1)) ((sized_iff _).mp Q))
  have S := (ports_sized D C).add A
  exact write (routed B) D C total A (route_commands B.readout B.word publicFits N
    ((sized_iff _).mp Q) ((sized_iff _).mp S) W)

def normalized : Family d where
  reserve := B.reserve
  data n := n+1+B.data n
  ancilla := B.ancilla
  readout := standard
  word := routed B
  writer := (assemble B).choose
  emits := (assemble B).choose_spec

end
end OwfCommit.CircuitBasis.Normalize
