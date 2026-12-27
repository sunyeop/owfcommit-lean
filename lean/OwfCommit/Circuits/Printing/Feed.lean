import OwfCommit.Circuits.Printing.Native
import OwfCommit.Circuits.Ancillas.Family

/-!
# Printing the deferred instructions of an adaptive call

The public size is put on the tape in unary before the request. This
avoids any assumption that a clock measured in the public size can be
bounded in terms of the raw request length alone.
-/
namespace OwfCommit.PrintedCircuit.Static

open CircuitDefer (Program Uniform)
open UniformTuringMachine (computes_iff)
open WordAlgorithmGrowth (Poly self)
open WordAlgorithmCalc (Fits Computes)
open WordAlgorithmJoin (plus number)
open WordAlgorithmPair (pair pack_len tail)
open CircuitSimulatorSource (act)
open CHVStartupWirePadding (pairBasis)
open ClassicalInteraction

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 260000

variable {X : Type} {r q s : X → ℕ} {u v : X → Message}

theorem withParameter (h : Computes r u v) :
    ∃ W : Writer, ∀ x, W.output (pair r u x) = v x := by
  have fits : Fits (fun x => (pair r u x).length) (pair r u) := self _
  have le : Poly (fun x => (pair r u x).length) r :=
    (self _).mono fun x => by simp only [pair,pack_len]; omega
  obtain ⟨f,t,e⟩ := CircuitSimulatorMask.total ((tail fits).seq (h.raise le))
  exact ⟨⟨f,(computes_iff _).mpr t⟩,e⟩

def deferred {n k : ℕ} (A : Program n k) : Flat (n+k+2) :=
  ⟨0,CircuitDefer.compile A⟩

theorem pair_end {m : ℕ} (i : Fin (2^m)) (b : Fin 1) :
    pairBasis m 0 (i,b) = i := by
  apply Fin.ext
  rw [pair_val]
  simp

theorem deferred_apply {n k t : ℕ} (A : Program n k) (ρ : JointOperator (2^(n+k+2)) t) :
    (deferred A).apply ρ = act (SimulatorCost.run (CircuitDefer.compile A)) ρ := by
  have K (b : Fin 1) : (deferred A).K b = SimulatorCost.run (CircuitDefer.compile A) := by
    ext i j : 1
    change SimulatorCost.run (CircuitDefer.compile A) (pairBasis _ 0 (i,b))
      (pairBasis _ 0 (j,0)) = _
    rw [pair_end,pair_end]
  change (∑ b : Fin 1, act ((deferred A).K b) ρ) = _
  rw [Fintype.sum_unique,K]

theorem deferred_writer {A : ∀ x, Program (q x) (s x)} (F : Fits r u)
    (J : Uniform r u A) :
    ∃ W : Writer, ∀ x, W.output (pair r u x) = (deferred (A x)).packet.code := by
  have T := WordAlgorithmPair.mk F (plus F (plus F J.data J.records) (number F 2))
    (J.forward F)
  exact withParameter T

end
end OwfCommit.PrintedCircuit.Static
