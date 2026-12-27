import OwfCommit.Arguments.PermutationIndex.Machines
import OwfCommit.Protocol.HonestImplementation.Runtime

/-! Account for the full permutation sampler with actual polynomial runtime bounds. -/
namespace OwfCommit.PermutationIndexCost

open StackProgramCode StackProgramUnary WordAlgorithmGrowth WordAlgorithmPair
open WordAlgorithmSequence (serial)
open UniformWordMachine (Result)
open HonestImplementationRuntime (volume metered poly_volume)
open PermutationIndexMachines (Arithmetic query answer)
open PermutationTapeMachine (Trial)
open PermutationIndexTable (tableOf)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def extent (h : ℕ) := h + (h*h+1+1)

def work (A : Arithmetic) (h : ℕ) := volume A.limit h + volume A.route (extent h)

theorem polynomial (A : Arithmetic) : Poly id (work A) := by
  have H := self (id : ℕ → ℕ)
  have K := H.add (((H.mul H).add (const _ 1)).add (const _ 1))
  exact (poly_volume A.limit H).add (poly_volume A.route K)

theorem budget {h : ℕ} (s : Bool × Trial h) : (query h s).length ≤ extent h := by
  rw [query,pack_len,List.length_cons,List.length_ofFn,extent]
  exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right
    (PermutationIndexWidth.length_le h) _) _) _

def selected {h : ℕ} (tapes : List (Trial h)) :=
  PermutationTapeMachine.scanMetered (h := h) (false,fun _ => false) tapes

def spent (w : Word) (y : Result) := w.length + y.steps + y.output.length

/-- The first run emits exactly the string compared to each trial. The second is
fed the metered scan result. Work includes both runs, both tape transfers, and
the scan, even if no trial succeeds. -/
theorem account (A : Arithmetic) (h : ℕ) (tapes : List (Trial h)) :
    ∃ first last : Result,
      A.limit.run (ones h).length (ones h) = some first ∧
      first.output = List.ofFn (PermutationTapeMachine.limit h) ∧
      A.route.run (query h (selected tapes).1).length (query h (selected tapes).1) = some last ∧
      last.output = serial ones (tableOf (PermutationTapeMachine.run h tapes)) ∧
      spent (ones h) first + (selected tapes).2 + spent (query h (selected tapes).1) last ≤
        PermutationTapeMachine.selectionCost h tapes.length + work A h := by
  obtain ⟨a,run,ok,time⟩ := (metered (A.limit_ok h) (show (ones h).length ≤ h by simp [ones])).1
  obtain ⟨b,exec,out,cost⟩ := (metered (A.route_ok h (selected tapes).1) (budget _)).1
  have eq : selected tapes = (tapes.foldl PermutationTapeMachine.advance (false,fun _ => false),
      PermutationTapeMachine.selectionCost h tapes.length) := PermutationTapeMachine.scanMetered_correct _ _
  refine ⟨a,b,run,ok,exec,?_,?_⟩
  · rw [out,eq]
    rfl
  · have scan : (selected tapes).2 = PermutationTapeMachine.selectionCost h tapes.length :=
      congrArg Prod.snd eq
    rw [scan,work,spent,spent]
    omega

end OwfCommit.PermutationIndexCost
