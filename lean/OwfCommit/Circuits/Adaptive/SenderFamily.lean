import OwfCommit.Circuits.Control.FeedforwardPrefix
import OwfCommit.Circuits.Participants.BitCompiler
import OwfCommit.Circuits.Adaptive.SourceInstall

/-!
# Adaptive commitment senders

Two TM0 transducers receive the unary security parameter and a bounded
prefix of the query. The first emits measurements, classical records
and conditionally executed gates. The second handles observed indices
and the coherent label function. The prefix limit is fixed before the
receiver chooses its coins. The same two machines serve all rounds.
-/
namespace OwfCommit.AdaptiveSender

open CircuitDefer (Program Valid)
open CircuitFeedforward (encode)
open UniformTuringMachine (Polynomial)
open WordAlgorithmPair (pack pack_len)
open WordAlgorithmCalc (Computes Fits identity)
open WordAlgorithmGrowth (Poly self const)
open WordAlgorithmJoin (digits number plus)
open WordAlgorithmMul (times power)

set_option maxHeartbeats 720000
set_option backward.isDefEq.respectTransparency false

def limit (c k n : ℕ) := c * (n+1)^k + 2

structure Input (c k : ℕ) where
  n : ℕ
  w : Message
  bound : w.length ≤ limit c k n

variable {c k : ℕ}

def input (x : Input c k) := pack x.n x.w

theorem limit_computes (c k : ℕ) : Computes id (digits id) (digits (limit c k)) := by
  have f := WordAlgorithmJoin.fit.mpr (self (id : ℕ → ℕ))
  exact plus f (times f (number f c) (power f (plus f (identity _ _) (number f 1)) k))
    (number f 2)

theorem fits (c k : ℕ) : Fits (Input.n (c := c) (k := k)) input := by
  have a : Poly id (limit c k) := WordAlgorithmJoin.size
    (WordAlgorithmJoin.fit.mpr (self _)) (limit_computes c k)
  apply (((self Input.n).add (const _ 1)).add (a.restrict Input.n)).mono
  intro x
  rw [input,pack_len]
  have := x.bound
  omega

structure Family where
  coefficient : ℕ
  degree : ℕ
  data : ℕ → ℕ
  records : ℕ → Message → ℕ
  program : ∀ n w, Program (data n) (records n w)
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

def operations (n : ℕ) (w : Message) := A.program n (A.atInput n w).w
def answer (n : ℕ) (w : Message) := A.out n (A.atInput n w).w

theorem ok (n : ℕ) (w : Message) : Valid (A.operations n w) := A.valid _ _

theorem uniform : CircuitDefer.Uniform Input.n input
    (fun x : A.Domain => A.program x.n x.w) :=
  (CircuitFeedforward.encode_iff (fits _ _)).mp A.writer

theorem printed : CircuitFeedforward.Delivered Input.n input
    (fun x : A.Domain => A.program x.n x.w) (fun x => A.valid x.n x.w) :=
  (CircuitFeedforward.delivered_iff _).mpr A.writer

end Family
end OwfCommit.AdaptiveSender
