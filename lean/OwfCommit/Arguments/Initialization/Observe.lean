import OwfCommit.Arguments.Initialization.Block
import OwfCommit.Arguments.Initialization.Tape
import OwfCommit.Arguments.Implementation.Fields

/-! The observer reads fixed-size chunks of the measured trace. A
zero-width slot still counts as a distinct time step. -/
namespace OwfCommit.ProverInitializationObserve

open FiniteGateSet (basis)
open UniformWordMachine (Machine)
open RoundSchedulePlan (Plan bytes bytes_length)
open CoherentSimulationShape (Setup bits of_bits traceWord input reads outputs workspace
  work_eq clock clock_length)
open CoherentSimulationPad (zeros)
open ProverInitializationBlock (mark)
open ProverInitializationRotate (tag_bits)
open ProverInitializationTrace (output length_output)
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSlice
open WordAlgorithmSum (numEq)
open HonestImplementationBits (len)
open ProverInitializationTape (Tape)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 2400

def unroll (k : ℕ) : ℕ → Word → List (Bits k)
  | 0,_ => []
  | n+1,x => bits k (x.take k) :: unroll k n (x.drop k)

theorem unroll_length (k t : ℕ) (x : Word) : (unroll k t x).length = t := by
  induction t generalizing x with
  | zero => rfl
  | succ n ih => rw [unroll,List.length_cons,ih]

theorem bytes_unroll (k t : ℕ) {x : Word} (len : x.length = t*k) :
    bytes (unroll k t x) = x := by
  induction t generalizing x with
  | zero => exact (List.eq_nil_of_length_eq_zero (by simpa using len)).symm
  | succ n ih =>
    rw [Nat.succ_mul] at len
    have L : (x.take k).length = k := by rw [List.length_take]; omega
    have R : (x.drop k).length = n*k := by rw [List.length_drop]; omega
    rw [unroll]
    change List.ofFn (bits k (x.take k)) ++ bytes (unroll k n (x.drop k)) = x
    rw [of_bits L,ih R,List.take_append_drop]

theorem unroll_bytes {k : ℕ} (h : List (Bits k)) :
    unroll k h.length (bytes h) = h := by
  induction h with
  | nil => rfl
  | cons b h ih =>
    change unroll k (h.length+1) (List.ofFn b ++ bytes h) = _
    rw [unroll,List.take_left' List.length_ofFn,List.drop_left' List.length_ofFn,ih]
    exact congrArg (· :: h) (List.ofFn_injective (of_bits List.length_ofFn))

variable (B : Setup) (M : Machine)

def skip := 1 + (B.header.length + (B.t+1) + B.c)

def trace (i : Fin (2^(workspace B M+2))) :=
  ((List.ofFn ((basis _).symm i)).drop (skip B)).take (B.t*B.k)

theorem trace_length (i : Fin (2^(workspace B M+2))) :
    (trace B M i).length = B.t*B.k := by
  rw [trace,List.length_take,List.length_drop,List.length_ofFn,work_eq,reads,skip]
  omega

def history (i : Fin (2^(workspace B M+2))) := unroll B.k B.t (trace B M i)

theorem trace_mark (P : Plan (2^B.p) B.k) {h : List (Bits B.k)} (hh : h.length = B.t) :
    trace B M (mark B M P h) = bytes h := by
  rw [trace,mark,tag_bits,SimulationBranchLayoutLabel.label,Equiv.symm_apply_apply]
  change ((List.ofFn (bits (workspace B M) (output B M P (zeros B.c) h)) ++
    [false,false]).drop (skip B)).take (B.t*B.k) = bytes h
  rw [of_bits (length_output B M P (zeros B.c) hh)]
  let front := [P.accept h] ++ (B.header ++ clock B B.t ++ List.ofFn (zeros B.c))
  have f : front.length = skip B := by
    simp only [front,skip,List.length_append,List.length_singleton,List.length_ofFn,clock_length B le_rfl]
  let tail := CoherentSimulationShape.zeroes ((B.t-h.length)*B.k) ++
    CoherentSimulationShape.zeroes (CoherentSimulationShape.work B M) ++
    List.ofFn (CoherentSimulationReport.answer B (P.accept h)) ++ [false,false] ++ [false,false]
  have eq : output B M P (zeros B.c) h ++ [false,false] = front ++ (bytes h ++ tail) := by
    simp only [front,tail,output,traceWord,input,List.append_assoc,List.cons_append,List.nil_append]
  rw [eq,List.drop_left' f,List.take_left' (show (bytes h).length = B.t*B.k by rw [bytes_length,hh])]

theorem marked (P : Plan (2^B.p) B.k) {h : List (Bits B.k)} (hh : h.length = B.t) :
    history B M (mark B M P h) = h := by
  rw [history,trace_mark B M P hh]
  exact (congrArg (fun t => unroll B.k t (bytes h)) hh.symm).trans (unroll_bytes h)

section Routine

variable {X : Type} {r : X → ℕ} {u : X → Word} (S : X → Setup)
    {i : ∀ x, Fin (2^(workspace (S x) M+2))}

theorem tape (base : Fits r u)
    (T : Computes r u (digits fun x => (S x).t)) (K : Computes r u (digits fun x => (S x).k))
    (C : Computes r u (digits fun x => (S x).c)) (H : Computes r u (fun x => (S x).header))
    (Y : Computes r u (fun x => List.ofFn ((basis (workspace (S x) M + 2)).symm (i x)))) :
    Tape r u (fun x => history (S x) M (i x)) := by
  have L := plus base (number base 1)
    (plus base (plus base (len base H) (plus base T (number base 1))) C)
  have F := WordAlgorithmSlice.take base (WordAlgorithmSlice.drop base Y L) (times base T K)
  refine ⟨K,numEq T (fun _ => (unroll_length ..).symm),F.output ?_⟩
  intro x
  exact (bytes_unroll _ _ (trace_length (S x) M (i x))).symm

end Routine
end
end OwfCommit.ProverInitializationObserve
