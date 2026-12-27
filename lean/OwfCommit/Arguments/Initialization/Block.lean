import OwfCommit.Arguments.Initialization.Trace
import OwfCommit.Arguments.Initialization.Rotate
import OwfCommit.Arguments.Implementation.Code

/-! The full controller as a typed opening block. Its memory is exactly
the original sender register; all history wires are measured. -/
namespace OwfCommit.ProverInitializationBlock

open ClassicalInteraction Matrix SimulatorCost FiniteGateSet
open UniformWordMachine (Machine)
open RoundSchedulePlan (Plan pad bytes)
open SimulationBranchTree (traces length_outcome outcome_injective)
open VerifierInputWalk (Steps)
open MeasuredGateError (kraus)
open AdaptivePath (Tree)
open CoherentSimulationPad (zeros)
open CoherentSimulationShape
open CoherentSimulationReport (answer verdict)
open CoherentSimulationStage (Bounded ComputesPlan state)
open SimulationBranchLayoutCode (forward)
open SimulationBranchLayoutLabel (label)
open ProverResponseLaw (insert)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 2400

open ProverInitializationRotate (wire lift tag)
open ProverInitializationWord (position)
open CircuitWiring (rename)
open ArgumentImplementationCode (Block)
open ProverInitializationTrace (output length_output)

theorem join {a b c : ℕ} (f : Fin a ↪ Fin b) (g : Fin b ↪ Fin c) :
    insert g * insert f = insert (f.trans g) := by
  ext i j : 1
  simp [Matrix.mul_apply,ProverResponseLaw.insert,mul_ite]

variable (B : Setup) (M : Machine) (P : Plan (2^B.p) B.k)

abbrev block : Block B.p :=
  ⟨workspace B M+2,rename (wire (B.p+workspace B M)) (forward B M)⟩

def mark (h : List (Bits B.k)) : Fin (2^(workspace B M+2)) :=
  tag (label B M (fun _ => P) (zeros B.c) h)

theorem finish {h : List (Bits B.k)} (hh : h.length = B.t) :
    insert (lift (B.p+workspace B M)) *
      insert (place B M rfl (output B M P (zeros B.c) h)) =
        insert (position B.p (mark B M P h)) := by
  rw [join,ProverInitializationRotate.place_eq B M (length_output B M P (zeros B.c) hh)]
  rfl

abbrev tree := traces P B.t []

theorem length (p : (tree B P).Path) : ((tree B P).outcome p).length = B.t := by
  simpa only [List.length_nil,Nat.zero_add] using length_outcome P B.t [] p

variable (size : Bounded B (fun _ => P))

def addr (size : Bounded B (fun _ => P)) : (tree B P).Path ↪ Fin (2^(workspace B M+2)) where
  toFun p := mark B M P ((tree B P).outcome p)
  inj' := by
    intro p q eq
    have same := ProverInitializationRotate.injective eq
    have hist := (SimulationBranchLayoutLabel.injective B M (fun _ => P) _ _ _
      _ (length B P p) (length B P q) same).2
    exact outcome_injective P (t := B.t)
      (fun h lt V hv => (size.bound (zeros B.c) h lt V hv).2.1) B.t [] (by simp) hist

variable (ok : ComputesPlan B M (fun _ => P)) (zero : B.c = 0)

include ok zero in
theorem columns :
    run (block B M).steps * insert (position B.p (e := workspace B M+2) 0) =
      ∑ p : (tree B P).Path, insert (position B.p (addr B M P size p)) *
          (tree B P).product p := by
  rw [← ProverInitializationRotate.initial B M,← join,← Matrix.mul_assoc]
  refine Eq.trans (congrArg (fun V => V * insert (place B M rfl (zeroes (workspace B M))))
    (ProverInitializationRotate.execute (B.p+workspace B M) (forward B M))) ?_
  rw [Matrix.mul_assoc,ProverInitializationTrace.columns B M P ok size zero,
    Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Matrix.mul_assoc,finish B M P (length B P p)]
  rfl

end
end OwfCommit.ProverInitializationBlock
