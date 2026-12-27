import OwfCommit.Circuits.Printing.BitWidth
import OwfCommit.Circuits.Printing.Mask
import OwfCommit.Circuits.Printing.Extend
import OwfCommit.Circuits.Printing.LiveOpening
import OwfCommit.Circuits.Printing.BitSupport

/-!
# Exact simulation of the sender with a separate measurement tape

The bound is proved on the support of the original, unstopped sender.
Widths do not depend on the public stopping predicate, receiver tape or
measurement history. All valid indices of the final label are covered.
-/
namespace OwfCommit.PrintedCircuit.Static.Window.FixedBit

open NativeSenderOpening ProverInstruments ClassicalInteraction
open SenderMachine (Query)
open NPRowCodec (encodeNat)
open HonestImplementationTiming (Efficient)
open SharedOpeningProgram (Hardware)
open WordAlgorithmGrowth (Poly)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 3600

variable (A : FixedBit) (P : BitProtocol) {U : ℕ → ℕ}

def fullInterpreter : Interpreter where
  Program := FixedBit
  circuit _ B n := B.full n

def fullExecution : ExecutionModel :=
  (fullInterpreter.semantics Efficient (fun _ _ _ => true)).execution

def replace (T : Box A.first.data) : FixedBit := ⟨A.first,T⟩

theorem transfer {T : Box A.first.data} {L : ℕ → ℕ}
    (h : A.Short P L) (g : A.later.Compares T L) :
    SameOpening P A.full (A.replace T).game := by
  let B := A.replace T
  refine sameOpening_live (d := fun n => 2^A.first.data n)
    (initial := A.first.state) (initial' := A.first.state)
    (send := A.fullSend) (send' := B.send) (prepare := A.prepare) (prepare' := B.prepare)
    (label := A.label) (label' := B.label) (read := A.fullDecision) (read' := B.decision)
    P (fun _ => rfl) ?_ ?_ ?_ ?_
  · intro n j hj y e
    exact g.run n _ (h.send n _ j y e hj) y.state
  · intro n y e
    exact g.trace n _ (h.prepare n _ y e) y.state.density
  · intro n y e i hi
    have hh := g.first n _ (h.label n _ y e i hi)
    exact congrArg (fun z : Message => (z.headD false,z.drop 1)) hh
  · intro n y e
    exact g.effect n _ (h.read n _ y e) true

/--
Enlarge the query window once so a bounded reader reproduces the full
readout on every relevant execution of `P`. The same enlarged reader works
for every stopping predicate.
-/
theorem widen (p : Poly id P.rounds) (u : Poly id U) (r : Responses P U) :
    ∃ L, Poly id L ∧ A.Short P L ∧ ∃ T : Box A.first.data,
      A.later.Compares T L ∧ SameOpening P A.full (A.replace T).game := by
  obtain ⟨L,l,h⟩ := A.short P p u r
  obtain ⟨T,g⟩ := A.later.extend l
  exact ⟨L,l,h,T,g,A.transfer P h g⟩

/--
For fixed `P` with polynomially many rounds and bounded replies, one
finite sender preserves the retained distribution and both opening scores
for every stopping predicate.
-/
theorem finite_of_full_reader (p : Poly id P.rounds) (u : Poly id U) (r : Responses P U) :
    ∃ M : Hardware, SameOpening P A.full (SenderMachine.interpreter.circuit P M) := by
  obtain ⟨_,_,_,T,_,s⟩ := A.widen P p u r
  obtain ⟨M,h⟩ := (A.replace T).lower P p
  exact ⟨M,s.trans h⟩

/--
Compile one finite sender into a circuit with full readout. The
initialization width is preserved and the same circuit works for all
commitment protocols.
-/
theorem full_reader_of_finite (M : Hardware) :
    ∃ B : FixedBit, B.first.data = Boot.data M ∧
      ∀ Q, SameOpening Q (SenderMachine.interpreter.circuit Q M) B.full := by
  obtain ⟨B,e,_,h⟩ := raise M
  exact ⟨B.mask,e,h⟩

theorem full_class_iff (p : Poly id P.rounds) (u : Poly id U) (r : Responses P U)
    (T : ℕ → Circuit) :
    (∃ M : Hardware, SameOpening P (SenderMachine.interpreter.circuit P M) T) ↔
      ∃ B : FixedBit, SameOpening P B.full T := by
  constructor
  · rintro ⟨M,e⟩
    obtain ⟨B,_,h⟩ := full_reader_of_finite M
    exact ⟨B,(h P).symm.trans e⟩
  · rintro ⟨B,e⟩
    obtain ⟨M,h⟩ := B.finite_of_full_reader P p u r
    exact ⟨M,h.symm.trans e⟩

theorem full_gap_eq {M : Hardware} {B : FixedBit}
    (h : SameOpening P (SenderMachine.interpreter.circuit P M) B.full) (n : ℕ) :
    (FixedExecution.execution.openingTest P M n).signedGap P n =
      (fullExecution.openingTest P B n).signedGap P n := h.gap n (fun _ => true)

/--
Under the round and reply bounds, collapse binding transfers in both
directions between finite senders and reusable circuits with full readout.
-/
theorem full_binding_iff (p : Poly id P.rounds) (u : Poly id U) (r : Responses P U) :
    CollapseBinding FixedExecution.execution P ↔ CollapseBinding fullExecution P := by
  constructor
  · intro h B
    change FixedBit at B
    obtain ⟨M,g⟩ := B.finite_of_full_reader P p u r
    simp only [← full_gap_eq P g.symm]
    exact h M
  · intro h M
    change Hardware at M
    obtain ⟨B,_,g⟩ := full_reader_of_finite M
    simp only [full_gap_eq P (g P)]
    exact h B

end
end OwfCommit.PrintedCircuit.Static.Window.FixedBit
