import OwfCommit.Circuits.Adaptive.SenderFamily
import OwfCommit.Circuits.GateLists.NandCompiler

/-!
# Reading graph replies after deferral

Start queries reach the observer unchanged. Send and answer queries
carry the original history followed by two work bits. Reading two
extra cells beyond the original prefix limit suffices even when the
history is longer than that limit.
-/
namespace OwfCommit.CircuitAdaptiveGraph

open AdaptiveSender (Family limit limit_computes fits)
open CircuitModel (ClassicalMap Frame)
open WordAlgorithmCalc (Computes Fits)
open WordAlgorithmGrowth (self)
open WordAlgorithmJoin (digits number plus size)
open WordAlgorithmSlice (take)
open WordAlgorithmFlush (fits_of_computes)
open StackProgramCompose (Outputs)
open UniformWordMachine (Machine)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 780000

private def restore (w : Message) : Message :=
  if w.take 1 = [true] then w.take (w.length - 2) else w

private theorem restore_take (w : Message) (k : ℕ) :
    (restore (w.take (k+2))).take k = (restore w).take k := by
  have first : (w.take (k+2)).take 1 = w.take 1 := by
    rw [List.take_take,min_eq_left (by omega)]
  unfold restore
  rw [first]
  split
  · simp only [List.length_take,List.take_take]
    congr 1
    omega
  · rw [List.take_take,min_eq_left (by omega)]

private theorem restore_append (w : Message) (flag : w.take 1 = [true]) :
    restore (w ++ [false,false]) = w := by
  have le : 1 ≤ w.length := by
    have h := congrArg List.length flag
    rw [List.length_take] at h
    change min 1 w.length = 1 at h
    omega
  rw [restore,List.take_append_of_le_length le,flag,ite_eq_left rfl]
  simp

private theorem read_map (A : Family) :
    ClassicalMap (fun n w => A.answer n (restore w)) := by
  intro X r n u w F N W
  have tag := WordAlgorithmEqual.words F (take F W (number F 1))
    (WordAlgorithmRelease.literal F [true])
  have len := W.seq (WordAlgorithmLength.length (fits_of_computes W F))
  have body : Computes r u (fun x => restore (w x)) :=
    WordAlgorithmPredicate.iteWord F tag
      (take F W (WordAlgorithmSub.minus F len (number F 2))) W
  have L := N.seq (((limit_computes A.coefficient A.degree).restrict n).raise (size F N))
  have input := WordAlgorithmPair.mk F N (take F body L)
  have O := (CircuitFeedforward.poly_iff (fits _ _)).mp A.reader
  exact input.seq ((O.restrict fun x => A.atInput (n x) (restore (w x))).raise (size F N))

theorem reader (A : Family) :
    ∃ O : Machine,
      (∀ n w, Frame n w → w.take 1 = [false] → Outputs O n w (A.answer n w)) ∧
      (∀ n w, Frame n w → w.take 1 = [true] →
        Outputs O n (w ++ [false,false]) (A.answer n w)) := by
  have U : Fits (id : ℕ → ℕ) (digits id) := WordAlgorithmJoin.fit.mpr (self _)
  have L := plus U (limit_computes A.coefficient A.degree) (number U 2)
  obtain ⟨O,run⟩ := CircuitModel.Network.framed L
    (fun n w => A.answer n (restore w)) (read_map A)
    (fun n w => congrArg (A.out n) (restore_take w (limit A.coefficient A.degree n)))
  refine ⟨O,fun n w hw flag => ?_,fun n w hw flag => ?_⟩
  · have e : restore w = w := by simp [restore,flag]
    simpa only [e] using run n w hw
  · simpa only [restore_append w flag] using run n _ (hw.append [false,false])

end OwfCommit.CircuitAdaptiveGraph
