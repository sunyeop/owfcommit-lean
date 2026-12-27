import OwfCommit.Circuits.Wiring.LayoutEmit

/-! Uniform generation and protected prefix checks for the fixed schedule
from the first stage through the final match readout. -/
namespace OwfCommit.CircuitWiringLayout

open StackProgramCode
open WordAlgorithmCalc WordAlgorithmJoin
open WordAlgorithmList (concatenate)
open GateArithmeticTable (index)
open HonestImplementationBits (len)
open VerifierInputWalk (Steps)
open VerifierInputList (Commands)
open CoherentSimulationShape (Setup workspace physical)
open CoherentSimulationLayout
open GateStream (rawStep)
open UniformWordMachine (Machine)
open CircuitWiringLayoutSizes (Sizes)
open CircuitWiringLayoutEmit (stage_commands conclude_commands)
open PhysicalGateSupport (stepBlockCheck)

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

def body (B : Setup) (M : Machine) : Steps (physical B M) :=
  (List.finRange B.t).flatMap (stage B M) ++ conclude B M

section Generation

variable {X : Type} {r : X → ℕ} {u : X → Word} (B : X → Setup) (M : Machine)

theorem commands_of_sizes (S : Sizes r u B) :
    Commands r u (fun x => (body (B x) M).map rawStep) := by
  have allStages := GateStreamCodeCommands.flat S.input S.t
    (f := fun x j => (stage (B x) M j).map rawStep)
    (stage_commands S.indexed M (fun i => i.2) (index S.input S.t))
  simp only [body,List.map_append,List.map_flatMap]
  exact concatenate S.input allStages (conclude_commands S M)

variable (input : Fits r u)
    (P : Computes r u (digits fun x => (B x).p))
    (K : Computes r u (digits fun x => (B x).k))
    (T : Computes r u (digits fun x => (B x).t))
    (C : Computes r u (digits fun x => (B x).c))
    (H : Computes r u (fun x => (B x).header))

include input P K T C H

private theorem sizes : Sizes r u B := ⟨input,P,K,T,C,len input H⟩

theorem workspace_digits :
    Computes r u (digits fun x => workspace (B x) M) :=
  (sizes B input P K T C H).workspaceDigits M

theorem physical_digits :
    Computes r u (digits fun x => physical (B x) M) :=
  (sizes B input P K T C H).physicalDigits M

theorem commands :
    Commands r u (fun x => (body (B x) M).map rawStep) :=
  commands_of_sizes B M (sizes B input P K T C H)

end Generation

section Protection

open CoherentSimulationPlace (Map)
open CircuitWiring (rename blockCheck_two)

variable (B : Setup) (M : Machine) (d : ℕ)

private theorem check {m n : ℕ} (f : Map) (w : f.width = m) (fit : f.span ≤ n)
    (l : Steps m) (low : 2 ≤ f.pos 0) :
    (rename (f.wire w fit) l).all (stepBlockCheck (d * 2^(n-2))) = true :=
  blockCheck_two _ l (fun i => low.trans (f.strict.monotone (Nat.zero_le i.val)))

theorem load_check :
    (load B M).all (stepBlockCheck (d * 2^(physical B M - 2))) = true :=
  check d (processor B M) (processor_width B M) (processor_span B M) _
    (by rw [processor,Map.pos]; omega)

theorem stage_check (j : Fin B.t) :
    (stage B M j).all (stepBlockCheck (d * 2^(physical B M - 2))) = true := by
  have act : (applyGates B M j).all (stepBlockCheck (d * 2^(physical B M - 2))) = true :=
    check d (quantum B M j.val) (quantum_width B M j.val) (quantum_span B M j) _
      (by rw [quantum,Map.pos]; omega)
  have tick : (advance B M j).all (stepBlockCheck (d * 2^(physical B M - 2))) = true :=
    check d (counter B j.val) (counter_width B j.val) (counter_span B M j) _
      (by rw [counter,Map.pos]; omega)
  simp only [stage,List.all_append,load_check,act,tick,Bool.and_self]

theorem conclude_check :
    (conclude B M).all (stepBlockCheck (d * 2^(physical B M - 2))) = true := by
  have read : (observe B M).all (stepBlockCheck (d * 2^(physical B M - 2))) = true :=
    check d (readout B M) (readout_width B M) (readout_span B M) _
      (by rw [readout,Map.pos]; omega)
  simp only [conclude,List.all_append,load_check,read,Bool.and_self]

/-- The two high-order wires are excluded independently of the number
of stages, so the entire body passes the physical block check. -/
theorem blockCheck :
    (body B M).all (stepBlockCheck (d * 2^(physical B M - 2))) = true := by
  rw [body,List.all_append,conclude_check,Bool.and_true]
  apply List.all_eq_true.mpr
  intro s hs
  obtain ⟨j,_,mem⟩ := List.mem_flatMap.mp hs
  exact List.all_eq_true.mp (stage_check B M d j) s mem

/-- In a power-of-two private dimension this is exactly the workspace
size used by the physical program. -/
theorem blockCheck_dim {D : ℕ} (dim : 2^B.p = D) :
    (body B M).all (stepBlockCheck (D * 2^workspace B M)) = true := by
  rw [← dim,← Nat.pow_add]
  simpa only [physical,Nat.add_sub_cancel,one_mul] using blockCheck B M 1

end Protection
end
end OwfCommit.CircuitWiringLayout
