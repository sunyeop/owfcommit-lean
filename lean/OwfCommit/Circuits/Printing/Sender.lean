import OwfCommit.Circuits.Printing.Simple
import OwfCommit.Circuits.Ancillas.Participant
import OwfCommit.Circuits.Ancillas.Sender
import OwfCommit.Circuits.Ancillas.GraphFamily

/-!
# Length-uniform participants with a clipped public input

The unitary is chosen before any public bits arrive. Its input consists
of a retained private state and a basis encoding of the public size and
bounded request. The same fixed observer handles classical messages,
opening labels and final decisions. Each call has fresh zero qubits.
-/
namespace OwfCommit.PrintedCircuit.Static

open ClassicalInteraction
open AdaptiveSender (Input input fits limit)
open FreshAncilla (Simple slice results)
open CircuitDefer (Program Valid)
open CircuitFeedforward (encode encode_iff)
open UniformTuringMachine (Polynomial)
open WordAlgorithmCalc (Computes)
open WordAlgorithmJoin (digits)
open WordAlgorithmPair (pack)
open CircuitStandard (Width width_iff)
open CircuitInverter (sized_iff)
open VerifierInputWalk (Steps)
open FiniteGateSet (basis)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
set_option maxRecDepth 2900

structure Sender where
  coefficient : ℕ
  degree : ℕ
  data : ℕ → ℕ
  data_width : Width data
  circuit : Family
  uniform : circuit.Uniform
  fitsData : ∀ x : Input coefficient degree, data x.n ≤ circuit.data (input x).length
  out : ℕ → Message → Message
  reader : Polynomial (Input.n (c := coefficient) (k := degree)) input (fun x => out x.n x.w)

namespace Sender
variable (A : Sender)

abbrev Domain := Input A.coefficient A.degree

def clip (n : ℕ) (w : Message) : A.Domain :=
  ⟨n,w.take (limit A.coefficient A.degree n),List.length_take_le ..⟩

def answer (n : ℕ) (w : Message) := A.out n (A.clip n w).w

def width (n : ℕ) (w : Message) := A.circuit.extra (pack n w).length (A.data n)
def work (n : ℕ) (w : Message) := A.width n (A.clip n w).w

abbrev Outcome (n : ℕ) (w : Message) := Fin (2^A.work n w * 2^0)

def row (n : ℕ) (w : Message) (i : A.Outcome n w) : Operator (2^A.data n) :=
  A.circuit.K (input (A.clip n w)).get (A.fitsData (A.clip n w)) (results (A.work n w) 0 i).1

def label (n : ℕ) (w : Message) (i : A.Outcome n w) : Bits (A.work n w) :=
  (basis _).symm (results (A.work n w) 0 i).1

theorem prepare :
    ∃ t : ∀ x : A.Domain, Steps (A.data x.n + A.width x.n x.w),
      CircuitDefer.Uniform Input.n input (fun x : A.Domain =>
        (⟨_,t x,fun _ => []⟩ : Simple (A.data x.n)).body) ∧
      ∀ x b, (⟨_,t x,fun _ => []⟩ : Simple (A.data x.n)).column b =
        A.circuit.K (input x).get (A.fitsData x) b := by
  have m : Computes id (digits id) (digits A.data) :=
    (sized_iff _).mp ((width_iff _).mp A.data_width)
  have I := fits A.coefficient A.degree
  have P : Computes Input.n input (digits fun x : A.Domain => A.data x.n) :=
    (WordAlgorithmPair.head (a := Input.n) (v := Input.w) I).seq
      (m.restrict (fun x : A.Domain => x.n))
  exact columns A.fitsData (fun _ _ => []) A.uniform I P

def lift (n : ℕ) (w : Message) : Simple (A.data n) :=
  ⟨A.width n w,if h : w.length ≤ limit A.coefficient A.degree n then
    A.prepare.choose ⟨n,w,h⟩ else [],fun _ => []⟩

theorem lift_eq (x : A.Domain) :
    A.lift x.n x.w = ⟨A.width x.n x.w,A.prepare.choose x,fun _ => []⟩ := by
  rw [lift,dite_eq_left x.bound]

def install : CircuitFreshParticipant.Family where
  coefficient := A.coefficient
  degree := A.degree
  data := A.data
  data_width := A.data_width
  work := A.width
  records _ _ := 0
  program n w := (A.lift n w).body
  valid n w := (A.lift n w).valid
  out := A.out
  writer := by
    have H : Polynomial Input.n input (fun x : A.Domain =>
        encode (⟨_,A.prepare.choose x,fun _ => []⟩ : Simple (A.data x.n)).body) :=
      (encode_iff (fits _ _)).mpr A.prepare.choose_spec.1
    convert H using 1
    funext x
    exact congrArg (fun v : Simple (A.data x.n) => encode v.body) (A.lift_eq x)
  reader := A.reader

theorem row_eq (n : ℕ) (w : Message) (i : A.Outcome n w) :
    A.row n w i = slice (A.install.operations n w)
      (results (A.work n w) 0 i).1 (results (A.work n w) 0 i).2 := by
  let x := A.clip n w
  let b := (results (A.work n w) 0 i).1
  let h := (results (A.work n w) 0 i).2
  have e : A.row n w i = (A.lift x.n x.w).column b := by
    unfold lift
    rw [dite_eq_left x.bound]
    exact (A.prepare.choose_spec.2 x b).symm
  rw [e]
  change _ = slice (A.lift x.n x.w).body b h
  rw [slice,Simple.path_body]
  rfl

theorem label_eq (n : ℕ) (w : Message) (i : A.Outcome n w) :
    A.label n w i =
      FreshAncilla.bits (results (A.work n w) 0 i).1 (results (A.work n w) 0 i).2 := by
  funext j
  exact (Fin.append_left _ _ j).symm

end Sender
end
end OwfCommit.PrintedCircuit.Static
