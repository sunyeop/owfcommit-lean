import OwfCommit.Circuits.Printing.Publish

/-!
# Publishing a clipped call with a fresh observation window

Keep the original query clipping for selecting the call and formatting
the observer input. The new public window separately decides whether the
observer may see the measured suffix. On a query strictly shorter than
that window it receives all the original bits, even when the old input
was saturated. The proof makes no promise at the new boundary.
-/
namespace OwfCommit.PrintedCircuit.Static.Window

open AdaptiveSender (Input input fits limit limit_computes)
open FreshAncilla (Simple Generated generated_iff)
open CircuitStandard (Width width_iff)
open CircuitInverter (sized_iff)
open CircuitDefer (Queries blank)
open CircuitFeedforward (encode_iff poly_iff)
open UniformTuringMachine (Polynomial)
open WordAlgorithmCalc (Computes identity)
open WordAlgorithmPair (head tail)
open WordAlgorithmJoin (digits)
open WordAlgorithmSlice (take drop)
open GateArithmeticPacket (cat)
open FiniteGateSet (basis)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000
set_option maxRecDepth 3300

variable {q : ℕ → ℕ} {c k : ℕ}

/-- The matched rows preserve all reports strictly inside the window.
There is no assumption on the reports at a full input port. -/
theorem publish_open (Q : Width q)
    (S : ∀ x : Input c k, Simple (q x.n))
    (read : ∀ x, Bits (S x).work → Message)
    (G : Generated Input.n word (fun x => (S x).body) read)
    (early : ℕ → Message → Message)
    (E : Polynomial (Input.n (c := c) (k := k)) input (fun x => early x.n x.w)) :
    ∃ T : Box q, (∀ n w, T.first n w = early n (w.take (limit c k n))) ∧
      ∀ n (w : Message), w.length < limit c k n →
        Aligned (S (bounded c k n w)) (T.call (T.clip n w))
          (read (bounded c k n w)) (T.answer (T.clip n w)) := by
  let I := frame_ok c k
  have D : Computes Input.n word (digits fun x : Input c k => q x.n) :=
    (word_n _ _).seq (((sized_iff q).mp ((width_iff q).mp Q)).restrict Input.n)
  obtain ⟨U,O⟩ := (generated_iff I.fits).mp G
  obtain ⟨W,F,h,a,e,_⟩ := I.print U
  let T : Box q := {
    coefficient := c
    degree := k
    width := Q
    circuit := F
    uniform := h.uniform
    room := fun x => F.reduced (grouping (q x.n) (S x).work 0) (e x)
    out := fun x z => read x (F.observe (q := q x.n) (w := (S x).work) (s := 0) (e x) z)
    reader := I.observer (w := fun x => (S x).work) (s := fun _ => 0) D U O h.uniform e
    early := early
    classical := E }
  refine ⟨T, fun _ _ => rfl, ?_⟩
  suffices ∀ x, x.w.length < limit c k x.n →
      Aligned (S x) (T.call x) (read x) (T.answer x) by
    intro n w short
    apply this (bounded c k n w)
    simpa only [bounded, List.take_of_length_le short.le] using short
  intro x short
  refine ⟨(S x).outcome.toEmbedding.trans (F.liftRow (e x)), ⟨?_,?_⟩, ?_⟩
  · intro i
    apply (T.column _ _).trans
    exact (h.lifted (a x) (e x) (S x).valid ((S x).outcome i)).trans
      ((S x).kraus i 0)
  · intro j miss
    apply (T.column _ _).trans
    apply h.zero (a x) (e x) (S x).valid j
    rintro ⟨u,rfl⟩
    obtain ⟨i,rfl⟩ := (S x).outcome.surjective u
    exact miss ⟨i,rfl⟩
  · intro i
    change read x (F.observe (q := q x.n) (w := (S x).work) (s := 0) (v := word x) (e x)
      (if x.w.length < limit c k x.n then
        (basis _).symm (F.liftRow (q := q x.n) (w := (S x).work) (s := 0)
          (v := word x) (e x) ((S x).outcome i)) else blank _)) = _
    rw [ite_eq_left short, F.observe_lift (q := q x.n) (w := (S x).work) (s := 0)
      (v := word x) (e x), Rows.bits_row]

namespace Box

variable (B : Box q) (c k : ℕ)

private theorem reclip :
    Computes (Input.n (c := c) (k := k)) input (fun x => input (B.clip x.n x.w)) := by
  have F := fits c k
  have N := head (a := Input.n) (v := Input.w) F
  have V := tail (a := Input.n) (v := Input.w) F
  have L := N.seq ((limit_computes B.coefficient B.degree).restrict Input.n)
  exact WordAlgorithmPair.mk F N (take F V L)

private theorem reformat :
    Computes (Input.n (c := c) (k := k)) word (fun x => word (B.clip x.n x.w)) :=
  ((unpadded c k).seq (B.reclip c k)).seq
    ((padded B.coefficient B.degree).restrict (fun x : Input c k => B.clip x.n x.w))

private theorem original_output :
    Computes (fun i : Queries B.extra => i.1.n) (appended word B.extra)
      (fun i => B.out i.1 i.2) := by
  have P := WordAlgorithmJoin.size (word_fits _ _) B.extra_code
  exact (poly_iff (appended_fit (word_fits _ _) P)).mp B.reader

/-- Parse the new padded request, re-encode the old clipped request, then
reattach exactly the same suffix before running the old observer. -/
private theorem reissue :
    Generated (Input.n (c := c) (k := k)) word (fun x => (B.call (B.clip x.n x.w)).body)
      (fun x => B.out (B.clip x.n x.w)) := by
  let j := fun x : Input c k => B.clip x.n x.w
  have I := frame_ok c k
  have W := B.reformat c k
  constructor
  · have F := word_fits B.coefficient B.degree
    have C := (poly_iff F).mp ((encode_iff F).mpr B.program)
    exact (poly_iff I.fits).mpr (W.seq (C.restrict j))
  · let m := fun x : Input c k => B.extra (j x)
    let p := fun i : Queries m => i.1
    let a (i : Queries m) : Queries B.extra := ⟨j i.1,i.2⟩
    have M := WordAlgorithmJoin.size I.fits (W.seq (B.extra_code.restrict j))
    have A := appended_fit I.fits M
    have R := I.read m M
    have L := R.seq ((WordAlgorithmLength.length I.fits).restrict p)
    have H : Computes (fun i : Queries m => i.1.n) (appended word m)
        (fun i => List.ofFn i.2) :=
      (drop A (identity _ _) L).output (fun _ => List.drop_left)
    have O := cat A (R.seq (W.restrict p)) H
    exact (poly_iff A).mpr (O.seq (B.original_output.restrict a))

theorem broaden :
    ∃ T : Box q, ∀ n (w : Message), w.length < limit c k n →
      T.first n w = B.first n w ∧ Aligned (B.call (B.clip n w)) (T.call (T.clip n w))
        (B.out (B.clip n w)) (T.answer (T.clip n w)) := by
  let j := fun x : Input c k => B.clip x.n x.w
  have E : Polynomial (Input.n (c := c) (k := k)) input (fun x => B.first x.n x.w) :=
    (poly_iff (fits c k)).mpr ((B.reclip c k).seq
      (((poly_iff (fits _ _)).mp B.classical).restrict j))
  obtain ⟨T,early,rows⟩ := publish_open B.width (fun x : Input c k => B.call (B.clip x.n x.w))
    (fun x => B.out (B.clip x.n x.w)) (B.reissue c k) B.first E
  refine ⟨T,?_⟩
  intro n w short
  refine ⟨(early n w).trans (congrArg (B.first n) (List.take_of_length_le short.le)),?_⟩
  have H := rows n w short
  change Aligned (B.call (B.clip n (w.take (limit c k n)))) (T.call (T.clip n w))
    (B.out (B.clip n (w.take (limit c k n)))) (T.answer (T.clip n w)) at H
  rw [List.take_of_length_le short.le] at H
  exact H

end Box
end
end OwfCommit.PrintedCircuit.Static.Window
