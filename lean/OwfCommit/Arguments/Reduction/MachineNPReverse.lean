import OwfCommit.Arguments.Reduction.MachineNPBase
import OwfCommit.Arguments.Reduction.NPAssign
import OwfCommit.Arguments.Reduction.NPWitness

/-! Evaluate a uniform verification circuit on a statement and an arbitrary
certificate. The length test reserves a wire for the delimiter, so decoding
the initialized certificate recovers the original word whenever it fits. -/
namespace OwfCommit.MachineNP

open ArgumentReduction
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmJoin (size)
open WordAlgorithmSlice (joinWords joinBound split)
open WordAlgorithmBit (readBit)
open WordAlgorithmPredicate (natLt)
open HonestImplementationBits (len both)

variable {R : Relation}

private def verdict (D : CircuitNP.Verifier R) (x w : Message) : Bool :=
  decide (w.length < (D.circuit x).width) &&
    CircuitNP.accepts (D.circuit x) (CircuitNP.seed (D.size x) w)

private theorem verdict_iff (D : CircuitNP.Verifier R) (x w : Message) :
    verdict D x w = true ↔ R x w := by
  rw [verdict,Bool.and_eq_true,decide_eq_true_eq,D.correct]
  have bound := (D.circuit x).bound.trans (Nat.le_succ _)
  constructor
  · rintro ⟨short,ok⟩
    rwa [CircuitNP.decode_seed w short bound] at ok
  · intro ok
    have short := D.balanced x w ok
    exact ⟨short,by rwa [CircuitNP.decode_seed w short bound]⟩

private theorem compute_verdict (D : CircuitNP.Verifier R)
    {X : Type} {r : X → ℕ} {u : X → Word} {x w : X → Message}
    (input : Fits r u) (hx : Computes r u x) (hw : Computes r u w) :
    Computes r u (fun y => [verdict D (x y) (w y)]) := by
  have p := fits_of_computes hx input
  have width := hx.seq ((D.uniform.width.restrict x).raise p)
  have last := hx.seq ((D.uniform.size.restrict x).raise p)
  have values := CircuitNP.uniform_assign D.uniform input hx hw
  have bit := readBit (v := fun y => CircuitNP.assign (D.circuit (x y)) (w y))
    (i := fun y => Fin.last (D.size (x y))) input values last
  exact both input (natLt input (len input hw) width) bit

/-- Build a polynomial-time decision procedure from a uniform circuit verifier. Reject
witnesses that leave no room for the delimiter, then evaluate the circuit on the padded
certificate. -/
theorem machine_of_circuits {R : ArgumentReduction.Relation} (h : CircuitNP.IsNP R) : IsNP R := by
  obtain ⟨D⟩ := h
  have room : Fits List.length (id : Message → Message) := self _
  obtain ⟨c,k,width⟩ := size room D.uniform.width
  let r := fun y : Message × Message => y.1.length + y.2.length
  have a : Fits r Prod.fst := (self r).mono fun y => Nat.le_add_right _ _
  have b : Fits r Prod.snd := (self r).mono fun y => Nat.le_add_left _ _
  have input := joinBound a b
  obtain ⟨hx,hw⟩ := split (u := Prod.fst) (v := Prod.snd) input
  have compute := compute_verdict D input hx hw
  obtain ⟨M,run⟩ := WordAlgorithmRelease.machine compute (fits_of_computes compute input)
  refine ⟨⟨c,k,M,fun x w ok => (D.balanced x w ok).le.trans (width x),?_⟩⟩
  intro x w
  obtain ⟨⟨out,t⟩,exec,eq⟩ := run (x,w)
  change out = [verdict D x w] at eq
  subst out
  exact ⟨verdict D x w,t,exec,verdict_iff D x w⟩

end OwfCommit.MachineNP
