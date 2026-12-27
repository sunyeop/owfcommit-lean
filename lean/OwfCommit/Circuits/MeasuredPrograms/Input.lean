import OwfCommit.Circuits.MeasuredPrograms.Born
import OwfCommit.Circuits.MeasuredPrograms.Spec
import OwfCommit.Simulation.Coherent.Machine

/-! Recover an arbitrary public input and the recorded prefix inside the adaptive controller. -/
namespace OwfCommit.MeasuredProgramInput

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

structure Config (X : Type) where
  size : X → ℕ
  arg : X → Word
  p : X → ℕ
  k : X → ℕ
  t : X → ℕ
  c : X → ℕ

variable {X : Type} (A : Config X) (a : X)

def header := pack (A.size a) (GraphWire.frame (A.arg a))

def setup : Setup := ⟨A.p a,A.k a,A.t a,A.c a,header A a⟩

theorem headerCode (room : Fits A.size A.arg) (R : Computes A.size A.arg (digits A.size)) :
    Computes A.size A.arg (header A) :=
  WordAlgorithmPair.mk room R (wrap room (identity _ _))

structure View (A : Config X) where
  J : X
  x : Bits (A.c J)
  hist : List (Bits (A.k J))
  extra : List (Bits (A.k J))
  bound : (hist ++ extra).length ≤ A.t J

variable {A} (z : View A)

abbrev B := setup A z.J

abbrev r := reads (B z)

def pad := zeroes (((B z).t - (z.hist ++ z.extra).length) * (B z).k)

def tape := input (B z) z.x z.hist.length (z.hist ++ z.extra)

def u := GateStream.unary (r z) ++ tape z

theorem valid : z.hist.length ≤ (B z).t := by
  have h := z.bound
  rw [List.length_append] at h
  exact (Nat.le_add_right _ _).trans h

theorem tape_size : (tape z).length = r z := input_length (B z) (valid z) z.x z.bound

theorem wrap_tape : u z = pack (r z) (tape z) := VerifierInputField.unary_append ..

variable (A)

theorem fits : Fits (@r _ A) u := by
  apply ((self _).add ((self _).add (const _ 1))).mono
  intro z
  rw [wrap_tape,pack_len,tape_size]

theorem scale : Poly (@r _ A) (fun z => A.size z.J) := by
  apply (self _).mono
  intro z
  change A.size z.J ≤ (header A z.J).length + _ + _ + _
  rw [header,pack_len]
  omega

def after (w : View A) : Word :=
  clock (B w) w.hist.length ++ List.ofFn w.x ++ bytes (w.hist ++ w.extra) ++ pad w

theorem field :
    Computes (@r _ A) u (fun w => A.arg w.J) ∧
    Computes (@r _ A) u (after A) := by
  have a : Computes (@r _ A) u (pair r tape) := (identity _ _).output wrap_tape
  have b := a.seq (WordAlgorithmPair.tail (fits_of_computes a (fits A)))
  have c : Computes (@r _ A) u (pair (fun w => A.size w.J)
      (fun w => GraphWire.frame (A.arg w.J) ++ after A w)) := by
    apply b.output
    intro w
    simp only [tape,input,after,pad,B,setup,header,pair,pack,List.append_assoc,List.cons_append]
  exact project (fits A) (c.seq (WordAlgorithmPair.tail (fits_of_computes c (fits A))))

variable {A} (z : View A)

def suffix := List.ofFn z.x ++ bytes (z.hist ++ z.extra) ++ pad z

theorem split :
    after A z = clock (B z) z.hist.length ++ suffix z := by
  simp only [after,suffix,List.append_assoc]

theorem tick :
    clock (B z) z.hist.length ++ suffix z =
      pack z.hist.length (zeroes ((B z).t-z.hist.length) ++ suffix z) := by
  have e : (B z).t + 1 - z.hist.length = ((B z).t-z.hist.length)+1 := by
    have := valid z
    omega
  simp only [clock,e,pack,ones,zeroes,List.replicate_succ,List.append_assoc,List.cons_append]

theorem tail (T : Computes (@r _ A) u (digits fun w => (B w).t)) :
    Computes (@r _ A) u (digits fun w => w.hist.length) ∧
    Computes (@r _ A) u suffix := by
  have F := fits A
  have S := (field A).2
  constructor
  · apply (prefixLen F S).output
    intro w
    simp only [digits,split,tick,WordAlgorithmFrame.leading_pack]
  · apply (WordAlgorithmSlice.drop F S (plus F T (number F 1))).output
    intro w
    rw [split,← clock_length _ (valid w),List.drop_left]

def remaining := bytes (z.hist ++ z.extra) ++ pad z

theorem suffix_eq : suffix z = List.ofFn z.x ++ remaining z := List.append_assoc ..

theorem rest_eq : remaining z = bytes z.hist ++ (bytes z.extra ++ pad z) := by
  simp only [remaining,bytes,List.flatMap_append,List.append_assoc]

theorem contents
    (T : Computes (@r _ A) u (digits fun w => (B w).t))
    (C : Computes (@r _ A) u (digits fun w => (B w).c))
    (K : Computes (@r _ A) u (digits fun w => (B w).k)) :
    Computes (@r _ A) u (fun w => List.ofFn w.x) ∧
    Computes (@r _ A) u (fun w => bytes w.hist) ∧
    Computes (@r _ A) u (digits fun w => w.hist.length) := by
  have F := fits A
  obtain ⟨L,S⟩ := tail T
  have len : ∀ w : View A, (List.ofFn w.x).length = (B w).c := fun w => List.length_ofFn
  refine ⟨?_,?_,L⟩
  · apply (WordAlgorithmSlice.take F S C).output
    intro w
    rw [suffix_eq,← len,List.take_left]
  · have D : Computes (@r _ A) u remaining := by
      apply (WordAlgorithmSlice.drop F S C).output
      intro w
      rw [suffix_eq,← len,List.drop_left]
    apply (WordAlgorithmSlice.take F D (times F L K)).output
    intro w
    have e : (bytes w.hist).length = w.hist.length * (B w).k := bytes_length w.hist
    rw [rest_eq,← e,List.take_left]

end

end OwfCommit.MeasuredProgramInput
