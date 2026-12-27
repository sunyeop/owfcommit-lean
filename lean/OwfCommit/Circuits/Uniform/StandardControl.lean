import OwfCommit.Circuits.Embedding.Basis
import OwfCommit.Circuits.Turing.TMReverseFamilies

/-!
# Classical computation of quantum operations on unknown data

A finite classical transducer sees the online bits and emits a
description of an addressed unitary. Its data width depends only on
the length of those bits. There is no gate-count parameter in the
hypothesis. The compiler extracts a bound and builds the selector bank.
-/
namespace OwfCommit.CircuitStandardControl

open CircuitTMReverse (Transduces transduces_iff)
open VerifierInputWalk (Steps)
open VerifierInputList (Commands)
open GateStream (rawStep encodeStep)
open WordAlgorithmSequence (serial)
open WordAlgorithmPair (pack pair bounded head tail)
open WordAlgorithmCalc (Fits Computes identity)
open WordAlgorithmJoin (digits)
open WordAlgorithmGrowth (self)
open WordAlgorithmFlush (fits_of_computes)
open UniformWordMachine (Machine)
open StackProgramCompose (Outputs)
open CircuitInverter (Sized sized_iff size_fuel)
open CircuitBasis (publicFits)
open GateStreamCodeMask (tape)
open UniformInverter (inputWord)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 810000
set_option maxRecDepth 2600

abbrev Query := Σ n, Bits n

def length (x : Query) := x.1
def bytes (x : Query) := List.ofFn x.2

abbrev Operations (q : ℕ → ℕ) := ∀ n, Bits n → Steps (q n)

variable {q : ℕ → ℕ} (W : Operations q)

def describe (x : Query) := pack (q x.1) (serial encodeStep ((W x.1 x.2).map rawStep))

def Generated : Prop := Transduces length bytes (describe W)

theorem fit : Fits length bytes := by
  exact (self length).mono fun x => by simp [bytes,length]

theorem index : Computes length bytes (digits length) := by
  apply (WordAlgorithmLength.length fit).output
  intro x
  simp [digits,bytes,length]

def masks (t : ℕ → ℕ) (x : Query) :=
  tape (q x.1) (t x.1) ((W x.1 x.2).map rawStep)

theorem fields (h : Generated W) :
    Sized q ∧ Commands length bytes (fun x => (W x.1 x.2).map rawStep) ∧
    ∃ t : ℕ → ℕ, Sized t ∧ ∀ n x, (W n x).length ≤ t n := by
  obtain ⟨M,e⟩ := (transduces_iff _ _ _).mp h
  have E := WordAlgorithmInvoke.computes (u := bytes) (v := describe W) M fit (self length) e
  let v (x : Query) := serial encodeStep ((W x.1 x.2).map rawStep)
  have F : Fits length (pair (fun x => q x.1) v) := fits_of_computes E fit
  have Q := E.seq (head F)
  let z : ℕ → Query := fun n => ⟨n,fun _ => false⟩
  have Z : Computes id (digits id) (fun n => bytes (z n)) := by
    apply (WordAlgorithmBit.uniformBits publicFits (identity id (digits id)) false).output
    intro n
    simp [z,bytes]
  refine ⟨(sized_iff _).mpr (Z.seq (Q.restrict z)),E.seq (tail F),
    M.fuel,size_fuel M,fun n x => ?_⟩
  obtain ⟨r,run,out⟩ := e ⟨n,x⟩
  have small := (M.run_bounds run).1.trans (M.run_bounds run).2
  rw [out] at small
  simp only [length,describe,serial,WordAlgorithmPair.pack_len,List.length_map] at small
  omega

theorem selectors (h : Generated W) :
    ∃ (M : Machine) (t : ℕ → ℕ), Sized q ∧ Sized t ∧
      (∀ n x, (W n x).length ≤ t n) ∧
      ∀ n x, Outputs M n (inputWord n x) (tape (q n) (t n) ((W n x).map rawStep)) := by
  obtain ⟨Q,C,t,T,bound⟩ := fields W h
  have S : Computes length bytes (masks W t) :=
    GateStreamCodeMask.record fit (Q.invoke fit index) (T.invoke fit index) C
  have F := bounded (self length) fit
  have U := (tail F).seq S
  obtain ⟨M,ok⟩ := WordAlgorithmRelease.machine U (fits_of_computes U F)
  refine ⟨M,t,Q,T,bound,fun n x => ?_⟩
  have e : inputWord n x = pair length bytes ⟨n,x⟩ := by
    simp [inputWord,GateStream.unary,pair,pack,length,bytes,StackProgramUnary.ones]
  rw [e]
  exact ok ⟨n,x⟩

end
end OwfCommit.CircuitStandardControl
