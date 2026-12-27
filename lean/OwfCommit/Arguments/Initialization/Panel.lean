import OwfCommit.Arguments.Initialization.Tape
import OwfCommit.Simulation.Coherent.Machine

/-! Clocked controller input for an arbitrary family of measured programs.
The instance is framed once so the clean-up pass can still read it when
the next measured slot is already occupied. -/
namespace OwfCommit.ProverInitializationPanel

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
open RoundSchedulePlan (Plan bytes bytes_length)
open CoherentSimulationShape (Setup bank reads outputs input input_length clock clock_length zeroes)
open CoherentSimulationStage (Bounded ComputesPlan)
open CoherentSimulationAligned (request)
open CoherentSimulationReport (answer)
open CoherentSimulationMachine (emitRequest emitAnswer)
open VerifierInputList (Commands)
open HonestImplementationCases (Bit)
open ProverInitializationTape (Tape)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false

structure Shape (X : Type) where
  n : X → ℕ
  u : X → Word
  p : X → ℕ
  k : X → ℕ
  t : X → ℕ
  c : X → ℕ

variable {X : Type} (S : Shape X)

def header (i : X) := pack (S.n i) (GraphWire.frame (S.u i))

def setup (i : X) : Setup := ⟨S.p i,S.k i,S.t i,S.c i,header S i⟩

structure Sized : Prop where
  fit : Fits S.n S.u
  count : Computes S.n S.u (digits S.n)
  width : Computes S.n S.u (digits S.p)
  slot : Computes S.n S.u (digits S.k)
  steps : Computes S.n S.u (digits S.t)
  coins : Computes S.n S.u (digits S.c)

theorem headCode (ok : Sized S) : Computes S.n S.u (header S) :=
  WordAlgorithmPair.mk ok.fit ok.count (wrap ok.fit (identity _ _))

structure View where
  i : X
  x : Bits (S.c i)
  hist : List (Bits (S.k i))
  extra : List (Bits (S.k i))
  le : (hist ++ extra).length ≤ S.t i

variable {S} (z : View S)

abbrev B := setup S z.i
abbrev size := reads (B z)
def tape := input (B z) z.x z.hist.length (z.hist ++ z.extra)
def raw := GateStream.unary (size z) ++ tape z

theorem valid : z.hist.length ≤ (B z).t := by
  have h := z.le
  rw [List.length_append] at h
  exact (Nat.le_add_right _ _).trans h

theorem tape_size : (tape z).length = size z := input_length (B z) (valid z) z.x z.le
theorem pack_eq : raw z = pack (size z) (tape z) := VerifierInputField.unary_append ..

def rest := bytes z.hist ++
  (bytes z.extra ++ zeroes ((S.t z.i - (z.hist ++ z.extra).length) * S.k z.i))
def tail := List.ofFn z.x ++ rest z
def after := clock (B z) z.hist.length ++ tail z

theorem tape_eq : tape z = pack (S.n z.i) (GraphWire.frame (S.u z.i) ++ after z) := by
  simp only [tape,input,after,tail,rest,B,setup,header,pack,bytes,List.flatMap_append,
    List.append_assoc,List.cons_append]

theorem after_eq :
    after z = pack z.hist.length (zeroes ((B z).t-z.hist.length) ++ tail z) := by
  have e : (B z).t + 1 - z.hist.length = ((B z).t-z.hist.length)+1 := by
    have := valid z
    omega
  simp only [after,clock,e,pack,ones,zeroes,List.replicate_succ,List.append_assoc,List.cons_append]

variable (S)

theorem sizeBound : Poly (size (S := S)) (fun z => S.n z.i) := by
  apply (self _).mono
  intro v
  change S.n v.i ≤ (header S v.i).length + _ + _ + _
  rw [header,pack_len]
  omega

theorem fit : Fits (size (S := S)) raw := by
  apply ((self _).add ((self _).add (const _ 1))).mono
  intro v
  rw [pack_eq,pack_len,tape_size]

theorem fields :
    Computes (size (S := S)) raw (fun v => S.u v.i) ∧
    Computes (size (S := S)) raw after := by
  have F := fit S
  have V : Computes (size (S := S)) raw (pair size tape) := (identity _ _).output pack_eq
  have T := V.seq (WordAlgorithmPair.tail (fits_of_computes V F))
  have E : Computes (size (S := S)) raw (pair (fun v => S.n v.i)
      (fun v => GraphWire.frame (S.u v.i) ++ after v)) := T.output tape_eq
  exact project F (E.seq (WordAlgorithmPair.tail (fits_of_computes E F)))

variable {S}

theorem pull {w : X → Word} (W : Computes S.n S.u w) :
    Computes (size (S := S)) raw (fun v => w v.i) :=
  (fields S).1.compose (f := View.i) W (sizeBound S)

theorem history (ok : Sized S) :
    Computes (size (S := S)) raw (fun v => List.ofFn v.x) ∧
    Tape (size (S := S)) raw View.hist := by
  have F := fit S
  have A := (fields S).2
  have L : Computes (size (S := S)) raw (digits fun v => v.hist.length) := by
    apply (prefixLen F A).output
    intro v
    simp only [digits,after_eq,WordAlgorithmFrame.leading_pack]
  have T : Computes (size (S := S)) raw tail := by
    apply (WordAlgorithmSlice.drop F A (plus F (pull (S := S) ok.steps) (number F 1))).output
    intro v
    exact List.drop_left' (clock_length _ (valid v))
  have X₀ : Computes (size (S := S)) raw (fun v => List.ofFn v.x) := by
    apply (WordAlgorithmSlice.take F T (pull (S := S) ok.coins)).output
    intro v
    exact List.take_left' List.length_ofFn
  have D : Computes (size (S := S)) raw rest := by
    apply (WordAlgorithmSlice.drop F T (pull (S := S) ok.coins)).output
    intro v
    exact List.drop_left' List.length_ofFn
  refine ⟨X₀,pull (S := S) ok.slot,L,?_⟩
  apply (WordAlgorithmSlice.take F D (times F L (pull (S := S) ok.slot))).output
  intro v
  exact List.take_left' (bytes_length v.hist)

end
end OwfCommit.ProverInitializationPanel
