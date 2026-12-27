import OwfCommit.Circuits.Printing.Equivalent
import OwfCommit.Circuits.Ancillas.Uniform
import OwfCommit.Circuits.Ancillas.NativeMatrix

/-!
# A measured native call as a fresh-register instruction

A uniformly generated native circuit receives an arbitrary retained
prefix and the public word on basis wires. The entire suffix may be
measured. The reader needs no information about how the word was loaded.
-/
namespace OwfCommit.PrintedCircuit.Static

open ClassicalInteraction Matrix
open FreshAncilla (Simple)
open CircuitContinuation (After follow)
open CircuitSimulatorSource (act)
open FiniteGateSet (basis)
open SharedOpening (decodeReport)
open CanonicalCircuit (Packet)
open VerifierInputWalk (Steps)
open GateStream (rawStep encodeStep)
open WordAlgorithmPair (pair pack pack_len tail)
open WordAlgorithmJoin (digits)
open WordAlgorithmCalc (Computes Fits identity)
open WordAlgorithmFlush (fits_of_computes)
open UniformTuringMachine (computes_iff unary_iff)
open CircuitBasis (publicFits)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 280000

namespace Family
variable (F : Family)

def followAll (v : Message) {p r : ℕ} (a : p ≤ F.data v.length)
    (answer : Bits (F.extra v.length p) → Message) (K : After (2^p) r)
    (ρ : JointOperator (2^p) r) :=
  ∑ b, K (decodeReport (answer ((basis _).symm b))) (act (F.K v.get a b) ρ)

theorem fields (h : F.Uniform) :
    Computes id (digits id) (digits F.data) ∧
    Computes id (digits id) (digits F.work) := by
  obtain ⟨s,p,_⟩ := h.printed
  have t : Computes id (digits id) (pair F.data (pair F.work s)) :=
    ((unary_iff _).mp p).computes
  have f := fits_of_computes t publicFits
  have u := t.seq (tail f)
  exact ⟨t.seq (WordAlgorithmPair.head f),
    u.seq (WordAlgorithmPair.head (fits_of_computes u publicFits))⟩

end Family

variable {X : Type} {r p : X → ℕ} {u : X → Message} {F : Family}
  (a : ∀ x, p x ≤ F.data (u x).length)
  (out : ∀ x, Bits (F.extra (u x).length (p x)) → Message)

theorem space (h : F.Uniform) (I : Fits r u) (P : Computes r u (digits p)) :
    Computes r u (digits fun x => F.extra (u x).length (p x)) := by
  have N := WordAlgorithmLength.length I
  obtain ⟨Q,A⟩ := F.fields h
  have D := N.seq ((Q.restrict (fun x => (u x).length)).raise I)
  have W := N.seq ((A.restrict (fun x => (u x).length)).raise I)
  exact WordAlgorithmJoin.plus I (WordAlgorithmSub.minus I D P)
    (WordAlgorithmJoin.plus I N W)

include a out in
theorem columns (h : F.Uniform) (I : Fits r u) (P : Computes r u (digits p)) :
    ∃ (w : ∀ x, Steps (p x+F.extra (u x).length (p x))),
      CircuitDefer.Uniform r u (fun x =>
        (⟨_,w x,out x⟩ : Simple (p x)).body) ∧
      ∀ x b, (⟨_,w x,out x⟩ : Simple (p x)).column b = F.K (u x).get (a x) b := by
  obtain ⟨W,g⟩ := reverse F h
  choose w e k using fun x => g (u x) (p x) (a x)
  let C (x : X) : Simple (p x) := ⟨_,w x,out x⟩
  have B := (identity r u).seq ((((computes_iff _).mp W.time).restrict u).raise I)
  have E : Computes r u (pair (fun x => p x + F.extra (u x).length (p x))
      (fun x => WordAlgorithmSequence.serial encodeStep ((w x).map rawStep))) :=
    B.output e
  refine ⟨w,Simple.uniform (C := C) I P (space h I P)
    (E.seq (tail (fits_of_computes E I))),k⟩

include a out in
theorem simple (h : F.Uniform) (I : Fits r u) (P : Computes r u (digits p)) :
    ∃ (w : ∀ x, Steps (p x+F.extra (u x).length (p x))),
      CircuitDefer.Uniform r u (fun x =>
        (⟨_,w x,out x⟩ : Simple (p x)).body) ∧
      ∀ x {t} (K : After (2^p x) t) ρ, F.followAll (u x) (a x) (out x) K ρ =
        follow (⟨_,w x,out x⟩ : Simple (p x)).run K ρ := by
  obtain ⟨w,H,k⟩ := columns a out h I P
  let C (x : X) : Simple (p x) := ⟨_,w x,out x⟩
  refine ⟨w,H,?_⟩
  intro x t K ρ
  change _ = follow (C x).run K ρ
  rw [Simple.follow_run]
  apply Finset.sum_congr rfl
  intro b _
  rw [Simple.branch,← k x b]
  rfl

end
end OwfCommit.PrintedCircuit.Static
