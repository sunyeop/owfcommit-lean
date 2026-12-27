import OwfCommit.Arguments.Verification.NetBase
import OwfCommit.Machines.WordAlgorithms.Predicate

/-! Select a field of a fixed gate template using the gate-type equality tests
and the unary slot number. The selected routine may also read the original input. -/

namespace OwfCommit.VerifierNetwork.Uniformity

open StackProgramCode WordAlgorithmCalc
open WordAlgorithmJoin (digits)
open WordAlgorithmRelease (literal)
open WordAlgorithmPredicate (Checks iteWord)
open WordAlgorithmSum (numEq testLt)
open WordAlgorithmVector (finite_select)

variable {X : Type} {r : X → ℕ} {u : X → Word}

theorem min_code {a b : X → ℕ} (d : Fits r u)
    (A : Computes r u (digits a)) (B : Computes r u (digits b)) :
    Computes r u (digits fun x => min (a x) (b x)) := by
  apply numEq (testLt d A B A B)
  intro x
  split <;> omega

variable {κ : Type} [Fintype κ] [DecidableEq κ]

private theorem byKind (d : Fits r u) (kind : X → κ)
    (K : ∀ k, Checks r u (fun x => kind x = k))
    (field : κ → X → Word) (H : ∀ k, Computes r u (field k)) :
    Computes r u (fun x => field (kind x) x) := by
  have scan (s : List κ) :
      Computes r u (fun x => if kind x ∈ s then field (kind x) x else []) := by
    induction s with
    | nil => simpa using literal d []
    | cons k s ih =>
      apply (iteWord d (K k) (H k) ih).output
      intro x
      by_cases e : kind x = k <;> simp [e]
  simpa using scan Finset.univ.toList

theorem lookup (d : Fits r u) (kind : X → κ) (slot : X → ℕ) (last : ℕ)
    (K : ∀ k, Checks r u (fun x => kind x = k)) (J : Computes r u (digits slot))
    (bound : ∀ x, slot x ≤ last) (field : κ → ℕ → X → Word)
    (H : ∀ k j, Computes r u (field k j)) :
    Computes r u (fun x => field (kind x) (slot x) x) := by
  let i := fun x => (⟨slot x, Nat.lt_succ_of_le (bound x)⟩ : Fin (last+1))
  apply byKind d kind K (fun k x => field k (slot x) x)
  intro k
  exact finite_select (idx := i) (tag := Fin.val) (v := fun j => field k j.val)
    d Fin.val_injective J (fun j => H k j.val)

end OwfCommit.VerifierNetwork.Uniformity
