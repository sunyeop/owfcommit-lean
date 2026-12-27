import OwfCommit.Circuits.Wiring.LayoutSizes

/-! Generate the four routed subroutines of the concrete layout, followed
by each stage and the terminal readout. -/
namespace OwfCommit.CircuitWiringLayoutEmit

open StackProgramCode
open WordAlgorithmCalc WordAlgorithmJoin WordAlgorithmSub WordAlgorithmMul
open WordAlgorithmRelease (literal)
open WordAlgorithmSequence (serial)
open WordAlgorithmList (concatenate)
open VerifierInputList (Commands)
open CoherentSimulationShape (Setup reads outputs work bank localWidth physical)
open CoherentSimulationLayout
open GateStream (rawStep encodeStep)
open ReversibleOWF (compileAtWidth)
open UniformWordMachine (Machine)
open CircuitWiringLayoutMap (Located stop skip use emit)
open CircuitWiringLayoutSizes (Sizes)

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r : X → ℕ} {u : X → Word} {B : X → Setup}
    (S : Sizes r u B) (M : Machine)

include S

theorem load_commands :
    Commands r u (fun x => (load (B x) M).map rawStep) := by
  have h := S.input
  have offset := plus h (plus h (number h 2) S.p) (number h 1)
  have pos : Located r u (fun x => processor (B x) M) :=
    skip offset (use (S.localDigits M) stop)
  exact emit (fun x => processor_width (B x) M) (fun x => processor_span (B x) M)
    (fun x => compileAtWidth M (reads (B x)) (outputs (B x))) h
    (S.localDigits M) (S.physicalDigits M) pos (S.native M).forward

theorem observe_commands :
    Commands r u (fun x => (observe (B x) M).map rawStep) := by
  have h := S.input
  have one := number h 1
  have pos : Located r u (fun x => readout (B x) M) :=
    skip (plus h (number h 2) S.p)
      (use one (skip (plus h S.readDigits (S.workDigits M)) (use one stop)))
  exact emit (fun x => readout_width (B x) M) (fun x => readout_span (B x) M)
    (fun _ => report) h (number h 2) (S.physicalDigits M) pos
    (literal h (serial encodeStep (report.map rawStep)))

theorem advance_commands (j : ∀ x, Fin (B x).t) (J : Computes r u (digits fun x => (j x).val)) :
    Commands r u (fun x => (advance (B x) M (j x)).map rawStep) := by
  have h := S.input
  have one := number h 1
  have offset := plus h (plus h (plus h (plus h (number h 2) S.p) one) S.header) J
  have pos : Located r u (fun x => counter (B x) (j x).val) :=
    skip offset (use one stop)
  exact emit (fun x => counter_width (B x) (j x).val) (fun x => counter_span (B x) M (j x))
    (fun _ => toggle) h one (S.physicalDigits M) pos
    (literal h (serial encodeStep (toggle.map rawStep)))

theorem apply_commands (j : ∀ x, Fin (B x).t) (J : Computes r u (digits fun x => (j x).val)) :
    Commands r u (fun x => (applyGates (B x) M (j x)).map rawStep) := by
  have h := S.input
  have one := number h 1
  have two := number h 2
  have q := plus h S.p S.k
  have beforeDigits := plus h (plus h (plus h (plus h one S.header) (plus h S.t one)) S.c)
    (times h J S.k)
  have afterDigits := plus h (plus h (times h (minus h S.t (plus h J one)) S.k)
    (S.workDigits M)) one
  have pos : Located r u (fun x => quantum (B x) M (j x).val) :=
    skip two (use S.p (skip beforeDigits (use S.k
      (skip afterDigits (use (plus h S.bankDigits two) stop)))))
  exact emit (fun x => quantum_width (B x) M (j x).val) (fun x => quantum_span (B x) M (j x))
    (fun x => GateStreamCodeLayer.layer ((B x).p + (B x).k) (B x).k) h
    (plus h (plus h q S.bankDigits) two) (S.physicalDigits M) pos
    (GateStreamCodeLayer.emit h q S.k)

theorem stage_commands (j : ∀ x, Fin (B x).t) (J : Computes r u (digits fun x => (j x).val)) :
    Commands r u (fun x => (stage (B x) M (j x)).map rawStep) := by
  have h := S.input
  have L := load_commands S M
  simp only [stage,List.map_append]
  exact concatenate h (concatenate h (concatenate h L (apply_commands S M j J)) L)
    (advance_commands S M j J)

theorem conclude_commands :
    Commands r u (fun x => (conclude (B x) M).map rawStep) := by
  simp only [conclude,List.map_append]
  exact concatenate S.input (load_commands S M) (observe_commands S M)

end
end OwfCommit.CircuitWiringLayoutEmit
