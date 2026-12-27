import OwfCommit.Circuits.Ancillas.Participant
import OwfCommit.Circuits.Adaptive.GraphReader

/-!
# Reading the work outcomes and adaptive records on graph requests

A start request is read directly. For moves the two deferral scratch
bits follow both measured registers. The observer only needs to inspect
two cells beyond its own input bound, even on arbitrarily long requests.
-/
namespace OwfCommit.CircuitFreshGraph

open CircuitFreshParticipant (Family)
open AdaptiveSender (limit limit_computes fits)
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

open private OwfCommit.CircuitAdaptiveGraph.restore
  OwfCommit.CircuitAdaptiveGraph.restore_take
  OwfCommit.CircuitAdaptiveGraph.restore_append from OwfCommit.Circuits.Adaptive.GraphReader
local notation "stripScratch" => OwfCommit.CircuitAdaptiveGraph.restore

private theorem read_map (A : Family) :
    ClassicalMap (fun n w => A.answer n (stripScratch w)) := by
  intro X r n u w F N W
  have tag := WordAlgorithmEqual.words F (take F W (number F 1))
    (WordAlgorithmRelease.literal F [true])
  have len := W.seq (WordAlgorithmLength.length (fits_of_computes W F))
  have body : Computes r u (fun x => stripScratch (w x)) :=
    WordAlgorithmPredicate.iteWord F tag
      (take F W (WordAlgorithmSub.minus F len (number F 2))) W
  have L := N.seq (((limit_computes A.coefficient A.degree).restrict n).raise (size F N))
  have input := WordAlgorithmPair.mk F N (take F body L)
  have O := (CircuitFeedforward.poly_iff (fits _ _)).mp A.reader
  exact input.seq ((O.restrict fun x => A.atInput (n x) (stripScratch (w x))).raise (size F N))

theorem reader (A : Family) :
    ∃ O : Machine,
      (∀ n w, Frame n w → w.take 1 = [false] → Outputs O n w (A.answer n w)) ∧
      (∀ n w, Frame n w → w.take 1 = [true] →
        Outputs O n (w ++ [false,false]) (A.answer n w)) := by
  have U : Fits (id : ℕ → ℕ) (digits id) := WordAlgorithmJoin.fit.mpr (self _)
  have L := plus U (limit_computes A.coefficient A.degree) (number U 2)
  obtain ⟨O,run⟩ := CircuitModel.Network.framed L
    (fun n w => A.answer n (stripScratch w)) (read_map A)
    (fun n w => congrArg (A.out n)
      (OwfCommit.CircuitAdaptiveGraph.restore_take w (limit A.coefficient A.degree n)))
  refine ⟨O,fun n w hw flag => ?_,fun n w hw flag => ?_⟩
  · have e : stripScratch w = w := by
      simp [OwfCommit.CircuitAdaptiveGraph.restore,flag]
    simpa only [e] using run n w hw
  · simpa only [OwfCommit.CircuitAdaptiveGraph.restore_append w flag] using
      run n _ (hw.append [false,false])

end OwfCommit.CircuitFreshGraph
