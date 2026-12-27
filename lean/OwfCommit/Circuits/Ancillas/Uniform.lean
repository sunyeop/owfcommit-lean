import OwfCommit.Circuits.Ancillas.Simple
import OwfCommit.Circuits.Ancillas.Generator
import OwfCommit.Circuits.Ancillas.SwapDefs
import OwfCommit.Circuits.GateLists.RoutingUniform
import OwfCommit.Simulation.Randomness.InitCommands

/-!
# Uniform generation with a persistent log and temporary qubits

The two swaps use the same addresses and the same number of pairs.
Between them the raw commands of the original call are unchanged.
A final list of X gates writes the computable mask on the private log.
-/
namespace OwfCommit.FreshAncilla

open VerifierInputWalk (Steps)
open VerifierInputList (Commands)
open GateStream (rawStep)
open WordAlgorithmCalc (Computes Fits)
open WordAlgorithmJoin (digits plus number)
open WordAlgorithmList (concatenate)
open WordAlgorithmRelease (literal)
open CircuitDefer (Uniform counts describe Descriptor)
open GateArithmeticTable (room)
open WordAlgorithmLoop (Range)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

variable {X : Type} {r q w b : X → ℕ} {z : X → Message}
  {A : ∀ x, Steps (q x+w x)} {mask : ∀ x, Bits (b x)}

theorem swap_uniform (F : Fits r z) (Q : Computes r z (digits q))
    (W : Computes r z (digits w)) (B : Computes r z (digits b)) (L : ∀ x, w x ≤ b x) :
    Commands r z (fun x => (swapWord (q x) (w x) (b x) (L x)).map rawStep) :=
  CircuitExchange.addresses_uniform (p := fun x => q x+b x+w x)
    F Q (plus F Q B) W (fun x => Nat.add_le_add_left (L x) (q x)) (fun _ => le_rfl)

theorem logged_uniform (F : Fits r z) (Q : Computes r z (digits q))
    (W : Computes r z (digits w)) (B : Computes r z (digits b))
    (S : Commands r z (fun x => (A x).map rawStep)) (L : ∀ x, w x ≤ b x)
    (M : Computes r z (fun x => List.ofFn (mask x))) :
    Commands r z (fun x =>
      (loggedWord (q x) (w x) (b x) (L x) (A x) (mask x)).map rawStep) := by
  have T := swap_uniform F Q W B L
  have H := SimulatorCoinsInitCommands.headerCommands F (plus F Q B) Q M
  simp only [logged_raw]
  exact concatenate F (concatenate F (concatenate F T S) T) H

namespace Simple

private theorem descriptor {p : ℕ} (c : Simple p) (j : Fin c.body.length) :
    describe (c.body.get j) = (⟨true,false,0,0,0,c.gates.map rawStep⟩ : Descriptor) := by
  have h : j = ⟨0,by simp [body]⟩ := Fin.eq_zero j
  subst j
  rfl

variable {C : ∀ x, Simple (q x)}

theorem uniform (F : Fits r z) (Q : Computes r z (digits q))
    (W : Computes r z (digits fun x => (C x).work))
    (S : Commands r z (fun x => (C x).gates.map rawStep)) :
    Uniform r z (fun x => (C x).body) := by
  have N : Computes r z (digits (counts (fun x => (C x).body))) := number F 1
  have R := room F N
  refine ⟨plus F Q W,number F 0,N,?_⟩
  simp only [descriptor]
  exact ⟨literal R [true],literal R [false],number R 0,number R 0,number R 0,
    (WordAlgorithmPair.tail R).seq
      (S.restrict (fun i : Range (counts (fun x => (C x).body)) => i.1))⟩

/-- The first descriptor recovers the original raw commands. Subtracting
the public width from the data width recovers the temporary width. -/
theorem uniform_iff (F : Fits r z) (Q : Computes r z (digits q)) :
    Uniform r z (fun x => (C x).body) ↔
      Computes r z (digits fun x => (C x).work) ∧
        Commands r z (fun x => (C x).gates.map rawStep) := by
  refine ⟨fun U => ⟨?_,?_⟩,fun h => uniform F Q h.1 h.2⟩
  · exact WordAlgorithmSum.numEq (WordAlgorithmSub.minus F U.data Q)
      (fun x => Nat.add_sub_cancel_left _ _)
  · let j : X → Range (counts (fun x => (C x).body)) := fun x => ⟨x,⟨0,by simp [counts,body]⟩⟩
    have S := U.slot.code.restrict j
    exact (WordAlgorithmPair.mk F (number F 0) (WordAlgorithmCalc.identity _ _)).seq S

end Simple
end OwfCommit.FreshAncilla
