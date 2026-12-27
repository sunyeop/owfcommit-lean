import OwfCommit.Circuits.Printing.Frame
import OwfCommit.Circuits.Printing.ExactRows

/-!
# A uniform classical reader on the entire physical suffix

The reader recomputes the work and history length from the request.
It reads exactly that prefix of the measured wires. The bound applies
even on strings which would occur with probability zero.
-/
namespace OwfCommit.PrintedCircuit.Static

open CircuitDefer (Program Uniform Observer Queries)
open WordAlgorithmGrowth (Poly)
open WordAlgorithmCalc (Computes Fits identity)
open WordAlgorithmLength (length)
open WordAlgorithmJoin (digits plus)
open WordAlgorithmSub (minus)
open WordAlgorithmSlice (take)
open CircuitFeedforward (poly_iff)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 370000

variable {X : Type} {r q w s : X → ℕ} {u : X → Message} {F : Family}
  {A : ∀ x, Program (q x+w x) (s x)} {out : ∀ x, Bits (w x+s x) → Message}

theorem observation_size (I : Fits r u) (Q : Computes r u (digits q)) (U : Uniform r u A) :
    Computes r u (digits fun x => w x+s x) := by
  apply (plus I (minus I U.data Q) U.records).output
  intro x
  simp [digits]

theorem Framed.observer (I : Framed r u) (Q : Computes r u (digits q))
    (U : Uniform r u A) (O : Observer r u out) (H : F.Uniform)
    (e : ∀ x, q x+w x+s x+2 ≤ F.data (u x).length) :
    Readable F r u q (fun x => out x ∘ F.observe (e x)) := by
  let m (x : X) := F.extra (u x).length (q x)
  let j (i : Queries m) := i.1
  have bound : Poly r m := WordAlgorithmJoin.size I.fits (space H I.fits Q)
  have J := appended_fit I.fits bound
  have R := I.read m bound
  let z (i : Queries m) : Queries (fun x => w x+s x) :=
    ⟨i.1,F.observe (e i.1) i.2⟩
  have n := R.seq ((length I.fits).restrict j)
  have a := R.seq ((observation_size I.fits Q U).restrict j)
  have c : Computes (fun i : Queries m => r i.1) (appended u m)
      (fun i => u i.1 ++ List.ofFn (z i).2) := by
    apply (take J (identity _ _) (plus J n a)).output
    intro i
    simp only [appended,z,j,F.observe_bits,List.take_append]
    simp
  exact (poly_iff J).mpr (c.seq (O.restrict z))

end OwfCommit.PrintedCircuit.Static
