import OwfCommit.Arguments.Verification.NetUniformLookup
import OwfCommit.Arguments.Verification.NetLayout

/-! Compute the NAND circuit descriptor of a wire in the expanded network.
The port of a gate refers either to a raw input or to the final slot of an
earlier gate. Template-local connections refer to slots in the current gate. -/

namespace OwfCommit.VerifierNetwork

open StackProgramCode WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin (digits number plus)
open WordAlgorithmMul (times)
open WordAlgorithmSub (minus)
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmRelease (literal)
open WordAlgorithmSum (testLt modulo)

set_option backward.isDefEq.respectTransparency false

namespace Uniformity

variable {κ ρ : Type} {f : Rule κ ρ} (T : Template f)
  {X : Type} (N : X → Network κ ρ) {r i : X → ℕ} {u : X → Word}

private theorem loc_code (d : Fits r u) (W : Computes r u (digits fun x => (N x).width))
    (I : Computes r u (digits i)) (j : ℕ) :
    Computes r u (digits fun x => loc T (N x) (i x) j) :=
  plus d (plus d W (times d I (number d (T.last+1)))) (number d j)

theorem addr_code (d : Fits r u) (W : Computes r u (digits fun x => (N x).width))
    (I : Computes r u (digits i))
    (P : ∀ p, Computes r u (digits fun x => (N x).port (i x) p)) (s : Source ρ) :
    Computes r u (digits fun x => addr T (N x) (i x) s) := by
  cases s with
  | inl p =>
    have shifted := loc_code T N d W (minus d (P p) W) T.last
    exact testLt d (P p) W (P p) shifted
  | inr j => exact loc_code T N d W I j

theorem size_code [DecidableEq κ] (M : Message → Network κ ρ) (h : Uniform M) :
    Computes List.length id (digits fun x => size T (M x)) := by
  have d : Fits (List.length (α := Bool)) id := self _
  have count := plus d h.last (number d 1)
  exact minus d (plus d h.width (times d count (number d (T.last+1)))) (number d 1)

end Uniformity

/-- Compiling a uniform finite-alphabet network with a fixed template preserves
uniform access to the number of wires and all four fields of each wire. -/
theorem uniform {κ ρ : Type} [Fintype κ] [Fintype ρ] [DecidableEq κ] {f : Rule κ ρ}
    (T : Template f) (N : Message → Network κ ρ) (h : Uniform N) :
    CircuitNP.Uniform (fun x => size T (N x)) (fun x => circuit T (N x)) := by
  have sizeN := Uniformity.size_code T N h
  refine ⟨sizeN,h.width,?_⟩
  intro X x r u t d H A
  let M := fun p => N (x p)
  let i := fun p => gate T (M p) (t p).val
  let j := fun p => slot T (M p) (t p).val
  let k := fun p => (M p).kind (i p)
  have len := fits_of_computes H d
  have W := H.seq ((h.width.restrict x).raise len)
  have S := H.seq ((sizeN.restrict x).raise len)
  have offset := minus d A W
  have block := number d (T.last+1)
  have I : Computes r u (digits i) := WordAlgorithmSum.floor d offset block
  have J : Computes r u (digits j) := modulo d offset block
  obtain ⟨K,P⟩ := h.access x i d H I (fun p => gate_le T (M p) (t p))
  have select := Uniformity.lookup d k j T.last K J
    (fun p => slot_le T (M p) (t p).val)
  have flag (a : κ → ℕ → Bool) :
      Computes r u (fun p => [a (k p) (j p)]) :=
    select (fun g q _ => [a g q]) (fun g q => literal d [a g q])
  have conn (a : κ → ℕ → Source ρ) :
      Computes r u (digits fun p => (pin T (M p) (i p) (a (k p) (j p))).val) := by
    apply select (fun g q => digits fun p => (pin T (M p) (i p) (a g q)).val)
    intro g q
    exact Uniformity.min_code d (Uniformity.addr_code T M d W I P (a g q)) S
  exact ⟨flag T.nand,flag T.bit,conn T.left,conn T.right⟩

end OwfCommit.VerifierNetwork
