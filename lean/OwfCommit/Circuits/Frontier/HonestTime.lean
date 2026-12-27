import OwfCommit.Circuits.Frontier.HonestCost
import OwfCommit.Circuits.Frontier.HonestWriter

/-!
# Time and size bounds on complete honest executions

Every invocation is charged its own unary circuit generator, physical wires,
gates and readout, as well as its classical evaluator clock and NAND wires.
The sums use the reached histories. Tapes, rank bits and challenges are
arbitrary. The graph bound is in n + statement length + witness length.
-/

namespace OwfCommit.FrontierCircuit.Honest

open ArgumentReduction (Relation)
open UniformDirectedCompiler (Compiler)
open CircuitHonest (Trial Batch Repetitions)
open WordAlgorithmGrowth (Poly const self)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 370000
set_option maxRecDepth 2400

variable {P : BitProtocol} {R : Relation} {D : Compiler R} {m : ℕ → ℕ}

namespace CommitmentCode

variable (C : CommitmentCode P)

/-- The per-call sum and the static replay are both covered. -/
theorem bit_time : Poly (Trial.n (P := P)) (fun z =>
    total C.calls.price z + C.trial.price z.input.length) := by
  obtain ⟨b,h,g,_⟩ := C.calls.charged
  exact ((h.restrict Trial.n).mono g).add C.trial.charged

theorem string_time (pub : Public m) : Poly (Batch.n (P := P) (m := m)) (fun z =>
    strings C.calls.price z + (C.batch m pub).price z.input.length) := by
  obtain ⟨b,h,_,g⟩ := C.calls.charged
  exact (((pub.polynomial.mul h).restrict Batch.n).mono (g m)).add (C.batch m pub).charged

end CommitmentCode

namespace ArgumentCode

variable (U : ArgumentCode P D)

def rates : Rates :=
  ⟨U.send.price,U.commitment.calls.price .reply,U.response.price,U.verifier.price⟩

def onlineCost := subtotal U.rates (P := P) (D := D)

theorem online_time : Poly Repetitions.size U.onlineCost := by
  have h : CircuitHonest.Width P.rounds := U.commitment.rounds.original.toExecution.realizes
  have r : Poly (Repetitions.size (P := P) (D := D)) (fun q => P.rounds q.sample.n) := by
    apply h.polynomial.compose (a := fun q : Repetitions P D => q.sample.n)
    exact (self _).mono fun q => Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have w : Poly (Repetitions.size (P := P) (D := D)) room :=
    ((U.replay.fits.add U.replay.toExecution.output).add r).add (const _ 1)
  let t := U.commitment.calls.device .reply
  exact cost_bound U.rates w (((U.send.price_poly.add (t.price_poly
    (U.commitment.calls.machine .reply))).add U.response.price_poly).add U.verifier.price_poly)

def preparation (q : Repetitions P D) :=
  let a := (q.sample.n,q.sample.x)
  (U.random .prover).price (query a).length + (U.random .verifier).price (query a).length +
    U.width.price (CircuitHonest.parameterWord q.params).length +
    U.reduction.graph.price (query a).length + U.reduction.translate.price q.sample.input.length

theorem prepare_time : Poly Repetitions.size U.preparation := by
  let a := fun q : Repetitions P D => (q.sample.n,q.sample.x)
  have le : Poly (Repetitions.size (P := P) (D := D)) (fun q => publicSize (a q)) :=
    (self _).mono fun _ => Nat.le_add_right _ _
  have p := ((U.random .prover).charged.restrict a).raise le
  have v := ((U.random .verifier).charged.restrict a).raise le
  have g := (U.reduction.graph.charged.restrict a).raise le
  exact (((p.add v).add (U.width.charged.restrict Repetitions.params)).add g).add
    (U.reduction.translate.charged.restrict Repetitions.sample)

theorem charged : Poly Repetitions.size (fun q =>
    U.preparation q + U.onlineCost q + U.replay.price q.input.length) :=
  (U.prepare_time.add U.online_time).add U.replay.charged

end ArgumentCode
end
end OwfCommit.FrontierCircuit.Honest
