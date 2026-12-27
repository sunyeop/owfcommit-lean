import OwfCommit.Circuits.MeasuredPrograms.Input
import OwfCommit.Simulation.BranchWeights.Layout

/-! Read the fair bits and all outcome slots directly from the physical register, including zero-width slots. -/
namespace OwfCommit.MeasuredProgramRead

open StackProgramCode (Word)
open StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin WordAlgorithmMul
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmPair (pack pair pack_len)
open WordAlgorithmScan (project prefixLen wrap)
open WordAlgorithmPredicate (natLt iteWord)
open GateArithmeticPacket (cat)
open UniformWordMachine (Machine)
open VerifierInputLoad (gatesOf)
open RoundSchedulePlan (bytes bytes_length)
open CoherentSimulationShape (Setup bank reads outputs input input_length clock clock_length zeroes)
open CoherentSimulationStage (Bounded ComputesPlan)
open MeasuredProgramSpec (Family Specification Uniform record)
open MeasuredProgramBorn (scheduled)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open CoherentSimulationShape (bits of_bits zeroes_len)
open CoherentSimulationPad (zeros)
open RoundSchedulePlan (bytes bytes_length)

theorem take_exact {n : ℕ} {a b : Word} (e : a.length = n) : (a ++ b).take n = a := by
  subst n
  rw [List.take_left]

theorem drop_exact {n : ℕ} {a b : Word} (e : a.length = n) : (a ++ b).drop n = b := by
  subst n
  rw [List.drop_left]

def chunks (k t : ℕ) (w : Word) : List (Bits k) :=
  match t with
  | 0 => []
  | n+1 => bits k (w.take k) :: chunks k n (w.drop k)

theorem chunks_len (k t : ℕ) (w : Word) : (chunks k t w).length = t := by
  induction t generalizing w <;> simp [chunks, *]

theorem bytes_chunks {k t : ℕ} {w : Word} (len : w.length = t*k) :
    bytes (chunks k t w) = w := by
  induction t generalizing w with
  | zero =>
    have : w = [] := List.eq_nil_of_length_eq_zero (by simpa using len)
    rw [this]
    rfl
  | succ t ih =>
    rw [Nat.succ_mul] at len
    have hh : (w.take k).length = k := by rw [List.length_take,len]; omega
    have ht : (w.drop k).length = t*k := by rw [List.length_drop,len]; omega
    rw [chunks]
    change List.ofFn (bits _ _) ++ bytes _ = _
    rw [of_bits hh,ih ht,List.take_append_drop]

theorem chunks_bytes {k t : ℕ} {h : List (Bits k)} (len : h.length = t) :
    chunks k t (bytes h) = h := by
  subst t
  induction h with
  | nil => rfl
  | cons b h ih =>
    change chunks k (h.length+1) (List.ofFn b ++ bytes h) = b :: h
    have e : (List.ofFn b).length = k := List.length_ofFn
    rw [chunks,take_exact e,drop_exact e,ih]
    exact congrArg (fun a => a :: h) (List.ofFn_injective (of_bits e))

def skip (B : Setup) := (2+B.p) + 1 + B.header.length + (B.t+1)

def remaining (B : Setup) (w : Word) := w.drop (skip B)

def tossed (B : Setup) (w : Word) := bits B.c ((remaining B w).take B.c)

def trail (B : Setup) (w : Word) :=
  chunks B.k B.t (((remaining B w).drop B.c).take (B.t*B.k))

theorem split (B : Setup) (x : Bits B.c) (h : List (Bits B.k)) (len : h.length = B.t)
    (pre rest : Word) (before : pre.length = skip B) :
    let w := pre ++ (List.ofFn x ++ (bytes h ++ rest))
    tossed B w = x ∧ trail B w = h := by
  have l : (List.ofFn x).length = B.c := List.length_ofFn
  have b : (bytes h).length = B.t*B.k := by rw [bytes_length,len]
  dsimp only [tossed,trail,remaining]
  rw [drop_exact before,take_exact l,drop_exact l,take_exact b,chunks_bytes len]
  exact ⟨List.ofFn_injective (of_bits l),rfl⟩

end

end OwfCommit.MeasuredProgramRead
