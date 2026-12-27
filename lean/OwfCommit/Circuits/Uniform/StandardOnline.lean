import OwfCommit.Circuits.Uniform.StandardBlock

/-!
# Running a fixed circuit block in the online model

The online procedure receives a bit string. It prefixes X gates to load
those bits and emits the given physical gates verbatim. The identity
holds for any block, including blocks that leave entangled workspace.
-/
namespace OwfCommit.CircuitStandardControl.Block

open CircuitTMReverse (transduces_iff)
open VerifierInputList (Commands)
open GateStream (rawStep encodeStep)
open WordAlgorithmSequence (serial)
open WordAlgorithmPair (pair head tail)
open WordAlgorithmCalc (Fits Computes identity)
open WordAlgorithmJoin (digits plus)
open WordAlgorithmFlush (fits_of_computes)
open CircuitInverter (Sized sized_iff)
open CircuitBasis (publicFits prepare input prepare_continue prepare_uniform)
open SimulatorCost (run)
open ProverResponseLaw (insert)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 770000

variable {q : ℕ → ℕ} (B : Block q)

abbrev wires (n : ℕ) := q n + (n + B.scratch n)

def online : Operations B.wires := fun n x =>
  prepare (q n) (B.scratch n) x ++ B.gate n

theorem program_size (n : ℕ) (x : Bits n) :
    (B.online n x).length + B.wires n ≤ n + B.size n := by
  have h := CircuitBasis.prepare_length (q n) (B.scratch n) x
  simp only [online,List.length_append,wires,size]
  omega

theorem fields :
    Sized q ∧ Sized B.scratch ∧
      Commands id (digits id) (fun n => (B.gate n).map rawStep) := by
  let l (n : ℕ) := serial encodeStep ((B.gate n).map rawStep)
  have P : Computes id (digits id) (pair q (pair B.scratch l)) := B.uniform.computes
  have F := fits_of_computes P publicFits
  have A := P.seq (tail F)
  have G := fits_of_computes A publicFits
  exact ⟨(sized_iff _).mpr (P.seq (head F)),(sized_iff _).mpr (A.seq (head G)),A.seq (tail G)⟩

theorem generated : Generated B.online := by
  obtain ⟨Q,A,U⟩ := B.fields
  have q' := Q.invoke fit index
  have a' := A.invoke fit index
  have X := prepare_uniform (fun i : Query => i.2) fit q' index a' (identity length bytes)
  have V := index.seq (U.restrict length)
  have W : Commands length bytes (fun x => (B.online x.1 x.2).map rawStep) := by
    simp only [online,List.map_append]
    exact WordAlgorithmList.concatenate fit X V
  have L : Computes length bytes (describe B.online) :=
    WordAlgorithmPair.mk fit (plus fit q' (plus fit index a')) W
  exact (transduces_iff _ _ _).mpr
    (WordAlgorithmRelease.machine L (fits_of_computes L fit))

theorem exact_run (n : ℕ) (x : Bits n) :
    run (B.online n x) * insert (input (q n) (B.scratch n) (fun _ : Fin n => false)) =
    run (B.gate n) * insert (input (q n) (B.scratch n) x) :=
  prepare_continue _ _ _ _

theorem roundtrip {W : Operations q} (h : B.Implements W) (n : ℕ) (x : Bits n) :
    run (B.online n x) * insert (input (q n) (B.scratch n) (fun _ : Fin n => false)) =
      insert (input (q n) (B.scratch n) x) * run (W n x) :=
  (B.exact_run n x).trans (h n x)

end
end OwfCommit.CircuitStandardControl.Block
