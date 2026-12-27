import OwfCommit.Circuits.Printing.Window

/-!
# One circuit per public clock, including the measurement reader

A common polynomial upper bound on the public packet size is enough.
The packet itself still reaches the same finite machines. The extra
unary fields and padding are generated and removed by uniform
transducers, even on a tape carrying the measured register.
-/
namespace OwfCommit.PrintedCircuit.Static

open WordAlgorithmCalc (Computes Fits identity)
open WordAlgorithmJoin (digits)
open WordAlgorithmGrowth (Poly self)
open WordAlgorithmPair (pair pack head)
open WordAlgorithmFlush (fits_of_computes)
open GateArithmeticPacket (cat)
open CircuitDefer (Queries)
open UniformTuringMachine (Polynomial)
open CircuitFeedforward (poly_iff)
open AdaptiveSender (Input limit)

section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 380000
set_option maxRecDepth 3000

variable {X : Type} {r : X → ℕ} {u v : X → Message}

theorem Parsed.change (I : Parsed r u) (J : Parsed r v)
    (g : Computes r u v) : Recode r u v := by
  refine ⟨I.fits,J.fits,g,?_⟩
  intro a h
  exact cat (appended_fit I.fits h)
    ((I.read a h).seq (g.restrict fun i : Queries a => i.1)) (I.suffix h)

namespace Sized

variable {c k : ℕ} (L : ∀ x, (u x).length ≤ limit c k (r x))

def point (x : X) : Input c k := ⟨r x,u x,L x⟩

def word (x : X) := Window.word (point L x)

theorem length (x : X) : (word L x).length = Window.capacity c k (r x) := Window.length (point L x)

theorem fits : Fits r (word L) :=
  ((Window.capacity_poly c k).restrict r).mono fun x => (length L x).le

theorem clock_le (x : X) : r x ≤ (word L x).length := by
  rw [length,Window.capacity]
  omega

theorem fixed : Framed r (word L) := by
  refine ⟨fits L,(self _).mono (clock_le L),?_⟩
  intro a T
  let j (i : Queries a) := r i.1
  have B := appended_fit (fits L) T
  have d : Computes j (appended (word L) a)
      (pair j (appended (fun x => Window.body (point L x)) a)) := by
    apply (identity _ _).output
    intro i
    simp only [appended,word,Window.word,point,pair,pack,j,List.append_assoc,List.cons_append]
  have N := d.seq (head (fits_of_computes d B))
  have D := N.seq ((Window.size c k).restrict j)
  apply from_length B _ (fun i => List.ofFn i.2) (fun _ => rfl)
  exact D.output fun i => by simp only [digits,length,j]

theorem parsed : Parsed r (word L) :=
  ⟨fits L,(Window.word_n _ _).restrict (point L),(fixed L).read⟩

variable (I : Parsed r u)

include I in
theorem write : Computes r u (word L) := by
  have W := WordAlgorithmPair.mk I.fits I.clock (identity _ _)
  exact W.seq ((Window.padded _ _).restrict (point L))

theorem back : Computes r (word L) u := (Window.word_w _ _).restrict (point L)

include I in
theorem recode : Recode r u (word L) ∧ Recode r (word L) u :=
  ⟨I.change (parsed L) (write L I),(parsed L).change I (back L)⟩

end Sized

theorem Dialogue.sized_iff {q : X → ℕ} {c k : ℕ} (I : Parsed r u)
    (L : ∀ x, (u x).length ≤ limit c k (r x))
    (Q : Polynomial r u (digits q)) (T : Dialogue.Law q) :
    Dialogue.Stack r u T ↔ Dialogue.Fixed r (Sized.word L) T := by
  obtain ⟨H,E⟩ := Sized.recode L I
  have mid : Dialogue.Adaptive r u T ↔ Dialogue.Adaptive r (Sized.word L) T :=
    ⟨E.adaptive,H.adaptive⟩
  exact (Dialogue.adaptive_iff I Q T).trans
    (mid.trans (Dialogue.exact_iff (Sized.fixed L) (E.run Q) T))

end
end OwfCommit.PrintedCircuit.Static
