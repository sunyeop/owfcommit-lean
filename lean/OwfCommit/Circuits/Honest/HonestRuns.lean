import OwfCommit.Protocol.HonestImplementation.Timing
import OwfCommit.Machines.WordAlgorithms.Total
import OwfCommit.Strings.Model
import OwfCommit.Arguments.Reduction.UniformDirectedCompiler

/-!
# From local deterministic machines to complete honest executions

A call uses the same packet as the implementation, including its possibly
malformed transcript or argument. A full run takes the bit and both random
tapes as explicit classical inputs. The iteration bound comes from the
publicly generated round count. Its space estimate only uses transcripts
actually reached on that input.
-/

namespace OwfCommit.CircuitHonest

open UniformWordMachine (Machine)
open StackProgramCompose (Outputs monotone)
open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin (digits size number)
open WordAlgorithmRelease (literal)
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmPair (pack pair)
open WordAlgorithmTrace (record)
open WordAlgorithmHistory (History singleton concat)
open WordAlgorithmLoop (Range)
open WordAlgorithmScan (wrap project)
open GateArithmeticPacket (cat)
open GateArithmeticTable (source)
open HonestImplementationWire (encode RunsOn)
open HonestImplementationTiming (Protocol)
open StringCommitment (Generated)
open GraphWire (frame)

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {P : BitProtocol} {X : Type} {r n : X → ℕ} {u v : X → Message}

/-- A total word function. The empty output on timeout only affects
inputs outside the specification of a total call. -/
def run (M : Machine) (w : Message) : Message :=
  WordAlgorithmTotal.output (M.run w.length w)

theorem run_computable (M : Machine) : Computes List.length id (run M) :=
  (WordAlgorithmTotal.machine (self _) M (identity _ _) (WordAlgorithmLength.length (self _))).2.1

theorem run_eq (M : Machine) {i : ℕ} {w z : Message}
    (h : Outputs M i w z) (len : i ≤ w.length) : run M w = z := by
  obtain ⟨y,hy,rfl⟩ := h
  have h' : M.run w.length w = some y :=
    M.program.run_more_fuel hy (monotone M len)
  rw [run,h']
  rfl

theorem invoke (input : Fits r u) (M : Machine)
    {t : X → Transcript} {b : X → Bool} {s a : X → Message}
    (N : Computes r u (digits n)) (T : History r u t)
    (B : Computes r u (fun x => [b x])) (S : Computes r u s) (A : Computes r u a)
    (H : ∀ x, RunsOn M (n x) (t x) (b x) (s x) (a x) (v x)) : Computes r u v := by
  let packet := fun x => encode (n x) (t x) (b x) (s x) (a x)
  have W : Computes r u packet := WordAlgorithmPair.mk input N
    (cat input (cat input (wrap input T) (wrap input S)) (cat input B A))
  have C := (run_computable M).restrict packet
  exact (W.seq (C.raise (fits_of_computes W input))).output fun x => run_eq M (H x) le_rfl

theorem generated {a : ℕ → ℕ} (input : Fits r u) (N : Computes r u (digits n))
    (A : Generated a) : Computes r u (digits fun x => a (n x)) := by
  have U := VerifierInputField.unary input N
  exact U.seq ((A.restrict n).raise (size input N))

/-- One deterministic execution after fixing the independent coin inputs. -/
structure Trial (P : BitProtocol) where
  n : ℕ
  bit : Bool
  sender : Bits (P.senderCoins n)
  receiver : Bits (P.receiverCoins n)

namespace Trial

variable (z : Trial P)

def input : Message := pack z.n (frame (List.ofFn z.sender) ++ z.bit :: List.ofFn z.receiver)

theorem input_length :
    z.input.length = z.n + 2 * P.senderCoins z.n + P.receiverCoins z.n + 3 := by
  rw [input,WordAlgorithmPair.pack_len,List.length_append,GraphWire.frame_length,
    List.length_cons,List.length_ofFn,List.length_ofFn]
  omega

def step (t : Transcript) : Transcript :=
  let w := P.send z.n z.bit z.sender t
  t ++ [(w,P.reply z.n z.receiver t w)]

def trace (i : ℕ) : Transcript := z.step^[i] []

def history := P.honestTranscript z.n z.bit z.sender z.receiver
def opening := P.openBit z.n z.bit z.sender z.history
def accepted := P.verify z.n z.history z.bit z.opening

/-- Full transcript, opening witness and acceptance bit. Both variable-length
outputs are framed separately. -/
def output : Message := frame (record z.history) ++ frame z.opening ++ [z.accepted]

theorem trace_next (i : ℕ) : z.trace (i+1) = z.step (z.trace i) :=
  Function.iterate_succ_apply' ..

theorem trace_limit (E : Protocol P) (i : ℕ) (h : i ≤ P.rounds z.n) :
    (record (z.trace i)).length ≤ E.scale.extent z.n := by
  have mono : Monotone fun k => (record (z.trace k)).length := by
    apply monotone_nat_of_le_succ
    intro k
    let t := z.trace k
    let w := P.send z.n z.bit z.sender t
    let e := [(w,P.reply z.n z.receiver t w)]
    rw [trace_next]
    change (record t).length ≤ (record (t ++ e)).length
    have a := WordAlgorithmGather.size_cat t e
    have b := WordAlgorithmGather.size_record e
    omega
  exact (mono h).trans (E.scale.history z.n z.bit z.sender z.receiver)

end Trial

variable (E : Protocol P) (H : Generated P.rounds)
include E H

/-- Every prefix, including the empty one, is constructed by a fixed
routine. One iteration appends the actual sender and receiver messages. -/
theorem history (input : Fits r u) (z : X → Trial P)
    (N : Computes r u (digits fun x => (z x).n))
    (B : Computes r u (fun x => [(z x).bit]))
    (S : Computes r u (fun x => List.ofFn (z x).sender))
    (R : Computes r u (fun x => List.ofFn (z x).receiver)) :
    History r u (fun x => (z x).history) := by
  let rounds := fun x => P.rounds (z x).n
  let logs := fun x i => record ((z x).trace i)
  let prev := fun i : Range rounds => i.1
  let t := fun i : Range rounds => (z i.1).trace i.2.val
  have cap := E.scale.polynomial.compose (a := fun x => (z x).n) (size input N)
  have bound : Fits (source rounds r) (WordAlgorithmFold.state rounds logs) :=
    (cap.restrict prev).mono fun i => (z i.1).trace_limit E _ i.2.isLt.le
  refine WordAlgorithmFold.fold (f := logs) input (generated input N H)
    (literal input [false]) bound ?_
  intro h U _ T
  have N' := U.seq (N.restrict prev)
  have B' := U.seq (B.restrict prev)
  have S' := U.seq (S.restrict prev)
  have R' := U.seq (R.restrict prev)
  let w := fun i : Range rounds => P.send (z i.1).n (z i.1).bit (z i.1).sender (t i)
  have W := invoke (v := w) (t := t) h E.code.send N' T B' S' (literal h [])
    (fun i => E.code.send_ok _ _ _ _)
  have Y := invoke (v := fun i => P.reply (z i.1).n (z i.1).receiver (t i) (w i))
    (b := fun _ => false) (t := t) h E.code.reply N' T (literal h [false]) R' W
    (fun i => E.code.reply_ok _ _ _ _)
  apply (concat (t := t) h T (singleton h W Y)).output
  intro i
  dsimp only [logs]
  rw [Trial.trace_next]
  rfl

theorem trial (input : Fits r u) (z : X → Trial P)
    (I : Computes r u (fun x => (z x).input)) :
    Computes r u (fun x => (z x).output) ∧ Computes r u (fun x => [(z x).accepted]) := by
  have packet : Fits r (pair (fun x => (z x).n)
      (fun x => frame (List.ofFn (z x).sender) ++ (z x).bit :: List.ofFn (z x).receiver)) :=
    fits_of_computes I input
  have N := I.seq (WordAlgorithmPair.head packet)
  obtain ⟨S,D⟩ := project input (I.seq (WordAlgorithmPair.tail packet))
  have B : Computes r u (fun x => [(z x).bit]) := WordAlgorithmArray.front input D
  have R : Computes r u (fun x => List.ofFn (z x).receiver) :=
    WordAlgorithmSlice.drop input D (number input 1)
  have T := history E H input z N B S R
  have W := invoke (v := fun x => (z x).opening) input E.code.opening N T B S (literal input [])
    (fun x => E.code.opening_ok _ _ _ _)
  have V := invoke (v := fun x => [(z x).accepted]) input E.code.verify N T B (literal input []) W
    (fun x => E.code.verify_ok _ _ _ _)
  exact ⟨cat input (cat input (wrap input T) (wrap input W)) V,V⟩

end OwfCommit.CircuitHonest
