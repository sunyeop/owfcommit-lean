import OwfCommit.Circuits.Printing.Box
import OwfCommit.Circuits.Printing.Marker
import OwfCommit.Circuits.Printing.Format
import OwfCommit.Circuits.Printing.Seed

/-!
# Uniform dispatch between an initial state and a preprinted call

The reserved two-bit tag selects the original initialization circuit.
Later calls take the same bounded public input at every turn. In bit
mode the sender uses one additional work wire to mark its measurement.
-/
namespace OwfCommit.PrintedCircuit.Static.Window.Box

open AdaptiveSender (Input input fits limit_computes)
open FreshAncilla (Simple)
open CircuitDefer (Uniform)
open CircuitFeedforward (encode encode_iff poly_iff)
open WordAlgorithmCalc (Fits Computes)
open WordAlgorithmPair (head tail)
open WordAlgorithmJoin (number)
open WordAlgorithmSlice (take)
open WordAlgorithmRelease (literal)
open WordAlgorithmPredicate (iteWord)
open GateArithmeticPacket (cat)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3200

def wrapped {q : ℕ} (f : Mode) (S : Simple q) : Simple q :=
  match f with
  | .bit => Marker.tagged S
  | .graph => S

variable (A : Origin) (B : Box A.data) (f : Mode)

def dispatch (n : ℕ) (w : Message) : Simple (A.data n) :=
  if w.take 2 = [false,false] then A.call n else wrapped f (B.call (B.clip n w))

/-- A longer inspection window does not affect the choice of circuit,
including on short requests. -/
theorem dispatch_take (n : ℕ) (w : Message) {K : ℕ} (le : B.window n ≤ K) :
    dispatch A B f n (w.take K) = dispatch A B f n w := by
  have two : 2 ≤ K := (Nat.le_add_left 2 _).trans le
  rw [dispatch,dispatch,List.take_take,min_eq_left two]
  split
  · rfl
  · have agree (x y : Message) (hx : x.length ≤ B.window n) (hy : y.length ≤ B.window n)
        (e : x = y) :
        wrapped f (B.call ⟨n,x,hx⟩) = wrapped f (B.call ⟨n,y,hy⟩) := by
      subst y
      rfl
    exact agree _ _ (List.length_take_le ..) (List.length_take_le ..)
      (by rw [List.take_take,min_eq_left le])

private theorem program_code {X : Type} {r q : X → ℕ} {u : X → Message}
    (S : ∀ x, Simple (q x)) (F : Fits r u) :
    Uniform r u (fun x => (S x).body) ↔
      Computes r u (fun x => encode (S x).body) :=
  (encode_iff F).symm.trans (poly_iff F)

private theorem wrapped_code :
    Computes (Input.n (c := B.coefficient) (k := B.degree)) word
      (fun x => encode (wrapped f (B.call x)).body) := by
  apply (program_code (fun x => wrapped f (B.call x)) (word_fits _ _)).mp
  cases f with
  | bit => exact Marker.uniform B.call (word_fits _ _) B.data B.program
  | graph => exact B.program

private theorem clipped_word (c k : ℕ) :
    Computes (Input.n (c := c) (k := k)) input
      (fun x => word (B.clip x.n x.w)) := by
  let j := fun x : Input c k => B.clip x.n x.w
  have I := fits c k
  have N := head (a := Input.n) (v := Input.w) I
  have W := tail (a := Input.n) (v := Input.w) I
  have L := N.seq ((limit_computes B.coefficient B.degree).restrict Input.n)
  have T : Computes (Input.n (c := c) (k := k)) input (fun x => input (j x)) :=
    WordAlgorithmPair.mk I N (take I W L)
  exact T.seq ((padded B.coefficient B.degree).restrict j)

/-- Uniformity holds on every polynomial inspection domain, independently
of how large the window used by the outer reader is. -/
theorem uniform_dispatch (c k : ℕ) :
    Uniform (Input.n (c := c) (k := k)) input
      (fun x => (dispatch A B f x.n x.w).body) := by
  have I := fits c k
  have N := head (a := Input.n) (v := Input.w) I
  have W := tail (a := Input.n) (v := Input.w) I
  have src : Computes (Input.n (c := c) (k := k)) input (fun x => CircuitAdaptiveSource.request x.n) :=
    cat I (literal I [false,false]) (WordAlgorithmPair.mk I N (literal I []))
  have init := (program_code A.call CircuitAdaptiveSource.fits).mp A.prepare.choose_spec.1
  have first := src.seq (init.restrict Input.n)
  have later := (clipped_word A B c k).seq
    ((wrapped_code A B f).restrict (fun x : Input c k => B.clip x.n x.w))
  have test := WordAlgorithmEqual.words I (take I W (number I 2)) (literal I [false,false])
  apply (program_code (fun x => dispatch A B f x.n x.w) I).mpr
  apply (iteWord I test first later).output
  intro x
  by_cases h : x.w.take 2 = [false,false]
  · rw [ite_eq_left h]
    apply congrArg (fun S : Simple (A.data x.n) => encode S.body)
    rw [dispatch,ite_eq_left h]
  · rw [ite_eq_right h]
    apply congrArg (fun S : Simple (A.data x.n) => encode S.body)
    rw [dispatch,ite_eq_right h]

end
end OwfCommit.PrintedCircuit.Static.Window.Box
