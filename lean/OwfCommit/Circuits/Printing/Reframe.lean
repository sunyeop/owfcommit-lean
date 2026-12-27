import OwfCommit.Circuits.Printing.ParsePort
import OwfCommit.Circuits.Printing.Dialogue

/-!
# Reframing an adaptive port without changing any quantum operation

When converting a round query to a circuit input we write two unary
fields. In the other direction we strip the same fields, also on the
tape carrying the measurement outcome. The original size convention
is used in both directions.
-/
namespace OwfCommit.PrintedCircuit.Static

open CircuitDefer (Program Queries)
open FreshAncilla (Generated generated_iff)
open CircuitFeedforward (poly_iff encode_iff)
open UniformTuringMachine (Polynomial)
open WordAlgorithmGrowth (Poly)
open WordAlgorithmCalc (Computes Fits identity)
open WordAlgorithmPair (pair pack tail)
open WordAlgorithmJoin (digits)
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmLength (length)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 440000

variable {X : Type} {r a q w s : X → ℕ} {u v z : X → Message}

structure Recode (r : X → ℕ) (u v : X → Message) : Prop where
  source : Fits r u
  target : Fits r v
  write : Computes r u v
  extend : ∀ a : X → ℕ, Poly r a → Computes (fun i : Queries a => r i.1)
    (appended u a) (appended v a)

theorem discard_headers {m : X → ℕ} (I : Fits r (pair r (pair m u))) :
    Computes r (pair r (pair m u)) u := by
  have g := tail I
  exact g.seq (tail (fits_of_computes g I))

theorem appended_frame (r : X → ℕ) (u : X → Message) (a : X → ℕ) (i : Queries a) :
    appended (frame r u) a i =
      pair (fun j : Queries a => r j.1)
        (pair (fun j => (u j.1).length) (appended u a)) i := by
  simp only [appended,frame,pair,pack,List.append_assoc,List.cons_append]

theorem forget (I : Fits r u) : Recode r (frame r u) u := by
  have F := (framed I).fits
  refine ⟨F,I,discard_headers F,?_⟩
  intro m b
  have J := appended_fit F b
  rw [show appended (frame r u) m = _ from funext (appended_frame r u m)] at J ⊢
  exact discard_headers J

theorem Parsed.prepare (I : Parsed r u) : Recode r u (frame r u) := by
  have F := I.fits
  refine ⟨F,(framed F).fits,
    WordAlgorithmPair.mk F I.clock (WordAlgorithmPair.mk F (length F) (identity _ _)),?_⟩
  intro m b
  let j (i : Queries m) := i.1
  have J := appended_fit F b
  have Z := I.read m b
  have H := WordAlgorithmPair.mk J (Z.seq (I.clock.restrict j))
    (WordAlgorithmPair.mk J (Z.seq ((length F).restrict j)) (identity _ _))
  exact H.output fun i => (appended_frame r u m i).symm

namespace Recode

variable (L : Recode r u v)
  {A : ∀ x, Program (q x+w x) (s x)} {out : ∀ x, Bits (w x+s x) → Message}

include L

theorem run (H : Polynomial r v z) : Polynomial r u z :=
  (poly_iff L.source).mpr (L.write.seq ((poly_iff L.target).mp H))

theorem generated (H : Generated r v A out) : Generated r u A out := by
  obtain ⟨U,O⟩ := (generated_iff L.target).mp H
  have d := WordAlgorithmJoin.size L.target U.data
  have h := WordAlgorithmJoin.size L.target U.records
  have b : Poly r (fun x => w x+s x) :=
    (d.add h).mono fun x => Nat.add_le_add_right (Nat.le_add_left _ _) _
  exact (generated_iff L.source).mpr
    ⟨(encode_iff L.source).mp (L.run H.1),(L.extend _ b).seq O⟩

theorem adaptive {T : Dialogue.Law q} (H : Dialogue.Adaptive r v T) :
    Dialogue.Adaptive r u T := by
  obtain ⟨w,s,A,g,o,U,k⟩ := H
  exact ⟨w,s,A,g,o,L.generated U,k⟩

end Recode
end OwfCommit.PrintedCircuit.Static
