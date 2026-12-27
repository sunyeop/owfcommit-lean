import OwfCommit.Circuits.Printing.BootIff
import OwfCommit.Circuits.Ancillas.Graph

/-!
# A uniform statement circuit followed by a generated prover device

One measurement produces a statement and its conditional private state. For
subsequent moves a `TM0` machine prints two NAND layouts and the device acts
on the surviving memory. The strategy is fixed before the graph reduction and
commitment protocol.
-/
namespace OwfCommit.PrintedCircuit.Static

open ArgumentReduction RelationExecution ProverInstruments
open SharedOpeningProgram (Hardware Program Query)
open CircuitModel (Strategy machine Network graphStrategy strategy_eq
  machine_false falseExperiment)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 410000
set_option maxRecDepth 3400

/--
A source supported on false statements and a continuation device that uses
its resulting memory.
-/
structure Prepared (R : Relation) where
  first : Origin
  only : first.FalseOnly R
  later : FrontierCircuit.Device

namespace Prepared

variable {R : Relation} (A : Prepared R)

def strategy : Strategy R where
  generate n := (A.first.generate n A.only).law
  start n x G := A.later.denote.read n (Query.start n ⟨x,G,0,fun _ => [],[],0⟩).encode
  moves _ n x G d := {
    send j e earlier t c := A.later.denote.act n d (Query.send n ⟨x,G,j,earlier,c,d⟩ e t).encode
    answer j t b c := A.later.denote.act n d (Query.answer n ⟨x,G,j,t,c,d⟩ b).encode }

def install : CircuitFreshSource.Prover R :=
  ⟨A.first.install,(A.first.false_iff R).mp A.only,A.later⟩

theorem strategy_eq_install : A.strategy = A.install.strategy := by
  simp only [strategy,Origin.generate_eq]
  rfl

theorem lower : ∃ M : Program R, graphStrategy R M = A.strategy := by
  rw [A.strategy_eq_install,← A.install.same]
  exact (FrontierCircuit.Device.false_strategy_iff _).mp ⟨A.install.target,rfl⟩

theorem raise (M : Program R) : ∃ A : Prepared R,
    A.first.data = Boot.data M.toHardware ∧ A.strategy = graphStrategy R M := by
  let N := M.toHardware
  have b : (machine N).FalseOnly R := (machine_false N R).mpr M.falseOnSupport
  obtain ⟨F,e,h,k,_⟩ := Origin.from_finite N
  let a := (k R).mpr b
  let B : Prepared R := ⟨F,a,FrontierCircuit.Device.ofNetwork (Network.ofHardware N)⟩
  refine ⟨B,e,Eq.trans ?_ (strategy_eq N b)⟩
  change strategy ⟨F,a,FrontierCircuit.Device.ofNetwork (Network.ofHardware N)⟩ = (machine N).strategy b
  simp only [strategy,FrontierCircuit.Device.hardware,CircuitModel.Interface.strategy]
  exact congrArg (fun gen => { (machine N).strategy b with generate := gen })
    (funext (Origin.samples h a b))

/--
These preparations and finite programs realize exactly the same complete
prover strategies.
-/
theorem strategy_iff (T : Strategy R) :
    (∃ M : Program R, graphStrategy R M = T) ↔ ∃ A : Prepared R, A.strategy = T := by
  constructor
  · rintro ⟨M,rfl⟩
    obtain ⟨B,_,e⟩ := raise M
    exact ⟨B,e⟩
  · rintro ⟨B,rfl⟩
    exact B.lower

/--
Compile one finite prover before choosing a reduction or protocol. For
every choice, the joint initialization distribution, histories at every
prefix and final acceptance distribution agree.
-/
theorem histories (M : Program R) :
    ∃ A : Prepared R, A.first.data = Boot.data M.toHardware ∧
      A.strategy.generate = (graphStrategy R M).generate ∧
      ∀ {K : ReductionModel} (D : WitnessPreservingReduction K R) (P : BitProtocol),
        (∀ n k, CircuitFreshGraph.Prover.history D P A.strategy n k = CircuitFreshGraph.Prover.history D P (graphStrategy R M) n k) ∧
        falseExperiment D P A.strategy = falseExperiment D P (graphStrategy R M) := by
  obtain ⟨B,p,e⟩ := raise M
  exact ⟨B,p,congrArg Strategy.generate e,
    fun _ _ => ⟨fun _ _ => by rw [e],by rw [e]⟩⟩

end Prepared
end
end OwfCommit.PrintedCircuit.Static
