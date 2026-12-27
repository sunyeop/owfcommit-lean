import OwfCommit.Circuits.Ancillas.Base
import OwfCommit.Circuits.Adaptive.VerifierFamily

/-!
# Two machine descriptions for an adaptive circuit with work qubits

The printed program gives the total quantum width, including temporary
qubits. The private prefix is prescribed by the input type. The observer
may read the terminal work measurement as well as the intermediate
measurements and computed NAND bits. It never sees implementation wires.
-/
namespace OwfCommit.FreshAncilla

open CircuitDefer (Program Valid Queries Uniform Observer)
open CircuitFeedforward (encode encode_iff poly_iff)
open UniformTuringMachine (Polynomial)
open AdaptiveVerifier (Input size input width fits ceiling dominates ceiling_poly)
open WordAlgorithmCalc (Fits)
open WordAlgorithmGrowth (Poly)
open WordAlgorithmFlush (fits_of_computes)

set_option maxHeartbeats 710000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r q w s : X → ℕ} {u : X → Message}
  {A : ∀ x, Program (q x + w x) (s x)} {out : ∀ x, Bits (w x + s x) → Message}

def Generated (r : X → ℕ) (u : X → Message) {q w s : X → ℕ}
    (A : ∀ x, Program (q x + w x) (s x))
    (out : ∀ x, Bits (w x + s x) → Message) : Prop :=
  Polynomial r u (fun x => encode (A x)) ∧
    Polynomial (fun i : Queries (fun x => w x + s x) => r i.1)
      (fun i => u i.1 ++ List.ofFn i.2) (fun i => out i.1 i.2)

theorem obs_fit (F : Fits r u) (U : Uniform r u A) :
    Fits (fun i : Queries (fun x => w x + s x) => r i.1) (fun i => u i.1 ++ List.ofFn i.2) := by
  have d := WordAlgorithmJoin.size F U.data
  have h := WordAlgorithmJoin.size F U.records
  apply ((F.add (d.add h)).restrict (fun i : Queries (fun x => w x + s x) => i.1)).mono
  intro i
  rw [List.length_append,List.length_ofFn]
  exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.le_add_left _ _) _) _

theorem generated_iff (F : Fits r u) :
    Generated r u A out ↔ Uniform r u A ∧ Observer r u out := by
  rw [Generated,encode_iff F]
  exact and_congr_right fun U => poly_iff (obs_fit F U)

theorem Generated.bound (g : Generated r u A out) (F : Fits r u) :
    Poly (fun i : Queries (fun x => w x + s x) => r i.1) (fun i => (out i.1 i.2).length) := by
  obtain ⟨U,O⟩ := (generated_iff F).mp g
  exact fits_of_computes O (obs_fit F U)

structure Family where
  coefficient : ℕ
  degree : ℕ
  work : Input coefficient degree → ℕ
  records : Input coefficient degree → ℕ
  program : ∀ x, Program (width x + work x) (records x)
  valid : ∀ x, Valid (program x)
  output : ∀ x, Bits (work x + records x) → Message
  generated : Generated size input program output

namespace Family

noncomputable section
variable (V : Family)

abbrev Domain := Input V.coefficient V.degree

theorem ready : Uniform size input V.program ∧ Observer size input V.output :=
  (generated_iff (fits _ _)).mp V.generated

def cap := ceiling (V.generated.bound (fits _ _))

theorem cap_poly : Poly id V.cap := ceiling_poly _

theorem out_le (x : V.Domain) (h : Bits (V.work x + V.records x)) :
    (V.output x h).length ≤ V.cap (size x) :=
  dominates (V.generated.bound (fits _ _)) ⟨x,h⟩

end
end Family
end OwfCommit.FreshAncilla
