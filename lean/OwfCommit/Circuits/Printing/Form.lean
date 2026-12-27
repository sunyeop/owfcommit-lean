import OwfCommit.Circuits.Printing.Sized

/-!
# The public input supplied to a verifier circuit

All three formats use exactly the same application query and active domain.
The direct format loads its bits unchanged. The framed format prepends
the public size and the bit length of the query, in unary. The padded
format fills the remaining slots so all queries at the same public
clock use one gate list. Both fields are generated from the original
bytes by a finite classical machine.
-/
namespace OwfCommit.PrintedCircuit.Static

open AdaptiveVerifier (Input input)
open CircuitFeedforward (poly_iff)
open UniformTuringMachine (Polynomial)
open WordAlgorithmCalc (Fits identity)
open WordAlgorithmJoin (digits)
open WordAlgorithmPair (pair pack_len)

inductive Form
  | direct
  | framed
  | padded

namespace Form

variable {c k : ℕ} (f : Form)

theorem room (x : Input c k) :
    (input x).length ≤ AdaptiveSender.limit c k (AdaptiveVerifier.size x) :=
  (AdaptiveVerifier.small x).trans (Nat.le_add_right _ 2)

def word (x : Input c k) :=
  match f with
  | direct => input x
  | framed => frame (AdaptiveVerifier.size (c := c) (k := k)) input x
  | padded => Sized.word (room (c := c) (k := k)) x

theorem recode (c k : ℕ) :
    Recode (AdaptiveVerifier.size (c := c) (k := k)) input f.word ∧ Recode (AdaptiveVerifier.size (c := c) (k := k)) f.word input := by
  have I := (parsed_query c k).1
  have same : Recode (AdaptiveVerifier.size (c := c) (k := k)) input input :=
    ⟨I.fits,I.fits,identity _ _,fun _ _ => identity _ _⟩
  cases f with
  | direct => exact ⟨same,same⟩
  | framed => exact ⟨I.prepare,forget I.fits⟩
  | padded => exact Sized.recode (room (c := c) (k := k)) I

theorem fits (c k : ℕ) : Fits (AdaptiveVerifier.size (c := c) (k := k)) f.word := (f.recode c k).1.target

theorem width (c k : ℕ) : Polynomial (AdaptiveVerifier.size (c := c) (k := k)) f.word (digits (AdaptiveVerifier.width (c := c) (k := k))) := by
  obtain ⟨I,h⟩ := parsed_query c k
  exact (f.recode c k).2.run ((poly_iff I.fits).mpr h)

theorem writes (c k : ℕ) : Polynomial (AdaptiveVerifier.size (c := c) (k := k)) input f.word := by
  have L := (f.recode c k).1
  exact (poly_iff L.source).mpr L.write

theorem clock_le (x : Input c k) :
    AdaptiveVerifier.size x ≤ (framed.word x).length := by
  simp only [word,frame,pair,pack_len]
  omega

theorem padded_le (x : Input c k) :
    AdaptiveVerifier.size x ≤ (padded.word x).length :=
  Sized.clock_le (room (c := c) (k := k)) x

theorem by_size (c k : ℕ)
    (T : Dialogue.Law (AdaptiveVerifier.width (c := c) (k := k))) :
    Dialogue.Stack AdaptiveVerifier.size input T ↔
      Dialogue.Fixed AdaptiveVerifier.size padded.word T := by
  obtain ⟨I,Q⟩ := parsed_query c k
  exact Dialogue.sized_iff I (room (c := c) (k := k)) ((poly_iff I.fits).mpr Q) T

end Form
end OwfCommit.PrintedCircuit.Static
