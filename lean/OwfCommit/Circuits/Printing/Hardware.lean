import OwfCommit.Circuits.Printing.Simple
import OwfCommit.Circuits.Ancillas.Family
import OwfCommit.Circuits.Ancillas.Install

/-!
# One finite-control machine for every native call in a public domain

The observer is a fixed finite TM0 reading the request followed by all
measured suffix bits. Its time bound is in the original public size.
A single hardware implementation works against every continuation
vanishing at zero, including the empty and zero-probability branches.
-/
namespace OwfCommit.PrintedCircuit.Static

open ClassicalInteraction
open CircuitContinuation (After follow)
open FreshAncilla (Simple obs_fit compile_uniform)
open CircuitDefer (Queries Observer)
open UniformTuringMachine (Polynomial)
open WordAlgorithmJoin (digits)
open WordAlgorithmCalc (Fits)
open CircuitModel (machine Network)
open SharedOpeningProgram (Hardware)
open WordAlgorithmGrowth (Poly)
open CircuitFeedforward (poly_iff)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
set_option maxRecDepth 2800

variable {X : Type} {r p : X → ℕ} {u : X → Message} {F : Family}

def Readable (F : Family) (r : X → ℕ) (u : X → Message) (p : X → ℕ)
    (out : ∀ x, Bits (F.extra (u x).length (p x)) → Message) :=
  Polynomial (fun i : Queries (fun x => F.extra (u x).length (p x)) => r i.1)
    (fun i => u i.1 ++ List.ofFn i.2) (fun i => out i.1 i.2)

variable (a : ∀ x, p x ≤ F.data (u x).length)
  (out : ∀ x, Bits (F.extra (u x).length (p x)) → Message)

def Serves (r : X → ℕ) (I : CircuitModel.Interface) : Prop :=
  ∀ x {t} (K : After (2^p x) t), (∀ y, K y 0 = 0) →
    ∀ ρ, F.followAll (u x) (a x) (out x) K ρ =
      follow (I.act (r x) (2^p x) (u x)) K ρ

theorem hardware (h : F.Uniform) (I : Fits r u) (P : Polynomial r u (digits p))
    (D : Readable F r u p out) :
    ∃ M : Hardware, Serves a out r (machine M) ∧
      Serves a out r (Network.ofHardware M).denote ∧ Poly id (Network.ofHardware M).budget := by
  obtain ⟨w,H,G⟩ := simple a out h I ((poly_iff I).mp P)
  let S (x : X) : Simple (p x) := ⟨_,w x,out x⟩
  have O : Observer r u out := (poly_iff (obs_fit I H)).mp D
  obtain ⟨M,k⟩ := compile_uniform H I O
  have stack : Serves a out r (machine M) := by
    intro x t K z ρ
    rw [G x K ρ]
    exact FreshAncilla.deferred (S x).body (S x).valid _ _ _ (out x)
      (k.stack.load x) (k.stack.read x) K z ρ
  exact ⟨M,stack,by rw [Network.hardware_eq]; exact stack,k.polynomial⟩

end
end OwfCommit.PrintedCircuit.Static
