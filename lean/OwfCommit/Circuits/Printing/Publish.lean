import OwfCommit.Circuits.Printing.Box
import OwfCommit.Circuits.Printing.Format
import OwfCommit.Circuits.Printing.Rows
import OwfCommit.Circuits.Printing.Copy

/-!
# One physical family for every padded query

The compiler keeps every nonzero measurement column. It also keeps
every reported word when the observation is constant on full queries.
The hypothesis is used only for the saturated observer input.
-/
namespace OwfCommit.PrintedCircuit.Static.Window

open AdaptiveSender (Input input limit)
open CircuitModel (machine Interface)
open SharedOpeningProgram (Hardware)
open FreshAncilla (Simple generated_iff)
open CircuitStandard (Width width_iff)
open CircuitInverter (sized_iff)
open WordAlgorithmCalc (Computes)
open WordAlgorithmJoin (digits)
open FiniteGateSet (basis)
open CircuitDefer (blank)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 540000
set_option maxRecDepth 3200

open FreshAncilla (Generated)
open UniformTuringMachine (Polynomial)

variable {q : ℕ → ℕ} {c k : ℕ}

def Aligned {d : ℕ} (S T : Simple d) (u : Bits S.work → Message)
    (v : Bits T.work → Message) : Prop :=
  ∃ e : Fin (2^S.work) ↪ Fin (2^T.work), Rows.Match S T e ∧
    ∀ i, v ((basis _).symm (e i)) = u ((basis _).symm i)

def bounded (c k n : ℕ) (w : Message) : Input c k :=
  ⟨n,w.take (limit c k n),List.length_take_le ..⟩

theorem publish (Q : Width q)
    (S : ∀ x : Input c k, Simple (q x.n))
    (read : ∀ x, Bits (S x).work → Message)
    (G : Generated Input.n word (fun x => (S x).body) read)
    (sat : ∀ x, limit c k x.n ≤ x.w.length → ∀ b b', read x b = read x b')
    (early : ℕ → Message → Message)
    (E : Polynomial (Input.n (c := c) (k := k)) input (fun x => early x.n x.w)) :
    ∃ B : Box q, (∀ n w, B.first n w = early n (w.take (limit c k n))) ∧
      ∀ n w, Aligned (S (bounded c k n w)) (B.call (B.clip n w))
        (read (bounded c k n w)) (B.answer (B.clip n w)) := by
  let I := frame_ok c k
  have D : Computes Input.n word (digits fun x : Input c k => q x.n) :=
    (word_n _ _).seq (((sized_iff q).mp ((width_iff q).mp Q)).restrict Input.n)
  obtain ⟨U,O⟩ := (generated_iff I.fits).mp G
  obtain ⟨W,F,h,a,e,_⟩ := I.print U
  let B : Box q := {
    coefficient := c
    degree := k
    width := Q
    circuit := F
    uniform := h.uniform
    room := fun x => F.reduced (grouping (q x.n) (S x).work 0) (e x)
    out := fun x => fun z => read x (F.observe (q := q x.n) (w := (S x).work) (s := 0) (e x) z)
    reader := I.observer (w := fun x => (S x).work) (s := fun _ => 0) D U O h.uniform e
    early := early
    classical := E }
  refine ⟨B,fun _ _ => rfl,?_⟩
  suffices ∀ x, Aligned (S x) (B.call x) (read x) (B.answer x) from
    fun n w => this (bounded c k n w)
  intro x
  refine ⟨(S x).outcome.toEmbedding.trans (F.liftRow (e x)),⟨?_,?_⟩,?_⟩
  · intro i
    apply (B.column _ _).trans
    exact (h.lifted (a x) (e x) (S x).valid ((S x).outcome i)).trans
      ((S x).kraus i 0)
  · intro j miss
    apply (B.column _ _).trans
    apply h.zero (a x) (e x) (S x).valid j
    rintro ⟨u,rfl⟩
    obtain ⟨i,rfl⟩ := (S x).outcome.surjective u
    exact miss ⟨i,rfl⟩
  · intro i
    change read x (F.observe (q := q x.n) (w := (S x).work) (s := 0) (v := word x) (e x) (if x.w.length < limit c k x.n then
      (basis _).symm (F.liftRow (q := q x.n) (w := (S x).work) (s := 0) (v := word x) (e x) ((S x).outcome i)) else blank _)) = _
    split
    · rw [F.observe_lift (q := q x.n) (w := (S x).work) (s := 0) (v := word x) (e x),Rows.bits_row]
    · exact sat x (by omega) _ _

end
end OwfCommit.PrintedCircuit.Static.Window
