import OwfCommit.Circuits.Turing.MathlibTMFamilies

/-!
# A boundary of the right-tape output convention

No TM0 instruction can remove a distant nonblank suffix in one step.
Consequently, on a given domain a polynomial-time right-tape function
has polynomial-length input exactly when it has polynomial-length output.
This matters for public-size interfaces that permit arbitrary suffixes.
-/
namespace OwfCommit.UniformTuringMachine

open Turing
open StateTransition (EvalsToInTime)
open CircuitTMReverse (Symbol Word Transduces Public)
open WordAlgorithmGrowth (Poly)
open WordAlgorithmPair (pack pack_len)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {Λ : Type} [Inhabited Λ]

theorem blank_of_output {T : Tape Symbol} {v : Word}
    (result : T.right₀ = word v) : Blank T v.length := by
  intro i h
  rw [← Tape.right₀_nth,result,word_nth,List.getElem?_eq_none h]

theorem Blank.before {M : TM0.Machine Symbol Λ} {a z : TM0.Cfg Symbol Λ}
    {n : ℕ} (h : Blank z.Tape n) (go : TM0.step M a = some z) :
    Blank a.Tape (n+1) := by
  obtain ⟨q,T⟩ := a
  obtain ⟨⟨p,s⟩,_,rfl⟩ := Option.map_eq_some_iff.mp go
  intro i le
  change T.nth i = none
  cases s with
  | write b =>
    have old : (T.write b).nth i = none := h i (by omega)
    rwa [Tape.write_nth,ite_eq_right (by omega)] at old
  | move d =>
    cases d with
    | left =>
      have old : (T.move .left).nth ((i+1 : ℕ) : ℤ) = none := h (i+1) (by omega)
      rwa [Tape.move_left_nth,show ((i+1 : ℕ) : ℤ) - 1 = i by omega] at old
    | right =>
      have old : (T.move .right).nth ((i-1 : ℕ) : ℤ) = none := h (i-1) (by omega)
      rwa [Tape.move_right_nth,show ((i-1 : ℕ) : ℤ) + 1 = i by omega] at old

theorem input_length (M : TM0.Machine Symbol Λ) {w v : Word} {z : TM0.Cfg Symbol Λ} {t : ℕ}
    (h : EvalsToInTime (TM0.step M) (TM0.init (w.map some)) (some z) t)
    (result : z.Tape.right₀ = word v) : w.length ≤ v.length + h.steps := by
  have blank : Blank (Tape.mk₁ (w.map some)) (v.length + h.steps) :=
    steps_induction M (P := fun b j => Blank b.Tape (v.length+j))
      (a := TM0.init (w.map some)) (z := z) (k := h.steps)
      (blank_of_output result) (fun _ _ _ go post => post.before go) h.evals_in_steps
  exact blank.length (Tape.mk'_right₀ _ _)

theorem Runs.input {M : TM0.Machine Symbol Λ} {w v : Word} {t : ℕ}
    (h : Runs M w v t) : w.length ≤ v.length + t := by
  obtain ⟨_,⟨e⟩,_,result⟩ := h
  exact (input_length M e result).trans (Nat.add_le_add_left e.steps_le_m _)

variable {X : Type} {r : X → ℕ} {u v : X → Word}

theorem Polynomial.length_iff (h : Polynomial r u v) :
    Poly r (fun x => (u x).length) ↔ Poly r (fun x => (v x).length) := by
  refine ⟨h.length,fun output => ?_⟩
  obtain ⟨_,_,_,_,c,k,run⟩ := h
  have t : Poly r (fun x => c*(r x+1)^k) := ⟨c,k,fun _ => le_rfl⟩
  exact (output.add t).mono fun x => (run x).input

theorem Polynomial.transduces_iff_input (h : Polynomial r u v) :
    Transduces r u v ↔ Poly r (fun x => (u x).length) :=
  h.emit_iff.trans h.length_iff.symm

/-- With an unlimited suffix, the explicitly emitting model and this
particular TM0 output convention have disjoint public-size classes. -/
theorem public_disjoint (f : ℕ → Word → Word)
    (h : Polynomial (X := ℕ × Word) Prod.fst (fun p => pack p.1 p.2) (fun p => f p.1 p.2)) :
    ¬ Public f := by
  intro machine
  obtain ⟨c,k,le⟩ := h.transduces_iff_input.mp machine
  have bad : (pack 0 (List.replicate c false)).length ≤ c * (0+1)^k :=
    le (0,List.replicate c false)
  simp [pack_len] at bad

end OwfCommit.UniformTuringMachine
