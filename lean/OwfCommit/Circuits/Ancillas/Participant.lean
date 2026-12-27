import OwfCommit.Circuits.Adaptive.SenderFamily
import OwfCommit.Circuits.Ancillas.Generator
import OwfCommit.Circuits.Uniform.Standard

/-!
# Adaptive participants with persistent and temporary registers

Both deterministic transducers receive the same bounded request.
The memory size is fixed by a unary printer. The work register and
the measurement history may depend on the request. Both are measured
before control returns, while the private prefix survives the call.
-/
namespace OwfCommit.CircuitFreshParticipant

open AdaptiveSender (Input input limit fits)
open CircuitDefer (Program Valid)
open CircuitFeedforward (encode)
open UniformTuringMachine (Polynomial)
open WordAlgorithmCalc (Computes)
open WordAlgorithmJoin (digits)
open CircuitStandard (Width width_iff)
open CircuitInverter (sized_iff)

set_option maxHeartbeats 660000
set_option backward.isDefEq.respectTransparency false

structure Family where
  coefficient : ℕ
  degree : ℕ
  data : ℕ → ℕ
  data_width : Width data
  work : ℕ → Message → ℕ
  records : ℕ → Message → ℕ
  program : ∀ n w, Program (data n + work n w) (records n w)
  valid : ∀ n w, Valid (program n w)
  out : ℕ → Message → Message
  writer : Polynomial (Input.n (c := coefficient) (k := degree)) input
    (fun x => encode (program x.n x.w))
  reader : Polynomial (Input.n (c := coefficient) (k := degree)) input
    (fun x => out x.n x.w)

namespace Family
variable (A : Family)

abbrev Domain := Input A.coefficient A.degree

def atInput (n : ℕ) (w : Message) : A.Domain :=
  ⟨n,w.take (limit A.coefficient A.degree n),List.length_take_le ..⟩

def temporary (n : ℕ) (w : Message) := A.work n (A.atInput n w).w
def history (n : ℕ) (w : Message) := A.records n (A.atInput n w).w
def measured (n : ℕ) (w : Message) := A.temporary n w + A.history n w

def operations (n : ℕ) (w : Message) := A.program n (A.atInput n w).w
def answer (n : ℕ) (w : Message) := A.out n (A.atInput n w).w

theorem ok (n : ℕ) (w : Message) : Valid (A.operations n w) := A.valid _ _

theorem uniform : CircuitDefer.Uniform Input.n input
    (fun x : A.Domain => A.program x.n x.w) :=
  (CircuitFeedforward.encode_iff (fits _ _)).mp A.writer

theorem retained :
    Computes Input.n input (digits fun x : A.Domain => A.data x.n) := by
  have m : Computes id (digits id) (digits A.data) :=
    (sized_iff _).mp ((width_iff _).mp A.data_width)
  exact (WordAlgorithmPair.head (a := Input.n) (v := Input.w) (fits _ _)).seq
    (m.restrict (fun x : A.Domain => x.n))

end Family
end OwfCommit.CircuitFreshParticipant
