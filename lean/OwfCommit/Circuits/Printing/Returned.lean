import OwfCommit.Circuits.Printing.Native
import OwfCommit.Circuits.Transcript.Basic

/-!
# One printed circuit with the statement register and the separate log

A private input is paired with a public tag and the blank transcript
label. Run the parsed circuit once, discard its zero-initialized suffix,
then read the bank and forget the public tag. These operations do not
act on the reference register.
-/
namespace OwfCommit.PrintedCircuit

open ArgumentReduction ClassicalInteraction Matrix
open CircuitSimulator (Algorithm)
open CircuitSimulatorTrace (wires embed)
open TranscriptCircuit (unpad Simulator Recorder)
open TranscriptBridge (attach keep)
open TranscriptBuffer (Processor)
open CompiledViews (withReference)
open scoped Kronecker

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

variable {K : ReductionModel} {R : Relation} (D : WitnessPreservingReduction K R)

def query (n : ℕ) (x : Message) (d M : ℕ) : Instance :=
  let g := D.target n x
  ⟨n,g.vertices,g.graph,(d*StatementRegister.width x)*M⟩

def withBank (s : Message) (x : Message) (d r : ℕ) (ρ : JointOperator d r)
    {M : ℕ} (a : Fin M) (fit : 2^Nat.clog 2 ((d * StatementRegister.width x)*M) = (d * StatementRegister.width x)*M) :
    Option (Operator ((d*M)*r)) :=
  let J := CompiledViews.embed x d ⊗ₖ (1 : Operator r)
  let state := embed (attach a (J * ρ * Jᴴ))
  let v := (runAll (wires ((d*StatementRegister.width x)*M)) s).map (fun I => I.branch () state)
  v.map fun σ =>
    (withReference (keep d (StatementRegister.width x) M) r).apply
      ((withReference (unpad fit) r).apply (jointToOperator σ))

theorem restored {B : Algorithm} {W : Writer} (h : Implements B W)
    (n : ℕ) (x : Message) (d r : ℕ) (ρ : JointOperator d r)
    {M : ℕ} (a : Fin M) (fit : 2^Nat.clog 2 ((d * StatementRegister.width x)*M) = (d * StatementRegister.width x)*M) :
    withBank (W.output (query D n x d M).input) x d r ρ a fit =
      some (TranscriptCircuit.execute D B n x d r ρ a fit) := by
  let J := CompiledViews.embed x d ⊗ₖ (1 : Operator r)
  have q := Implements.joint B h (query D n x d M) (embed (attach a (J * ρ * Jᴴ)))
  dsimp only [query] at q
  dsimp only [withBank,query,TranscriptCircuit.execute]
  rw [q,Option.map_some,FrontierCircuit.Simulation.graph_eq]

theorem private_result {B : Algorithm} {W : Writer} (h : Implements B W)
    (n : ℕ) (x : Message) (d r : ℕ) (ρ : JointOperator d r)
    {M : ℕ} (a : Fin M) (fit : 2^Nat.clog 2 ((d * StatementRegister.width x)*M) = (d * StatementRegister.width x)*M) :
    withBank (W.output (query D n x d M).input) x d r ρ a fit =
      some ((withReference (TranscriptCircuit.privateSimulator D B n x d a fit) r).apply
        (jointToOperator ρ)) := by
  rw [TranscriptCircuit.execute_channel,restored D h]

variable {H : Processor} (S : Simulator H) (A : TranscriptCircuit.Subject)

def task (n : ℕ) (x : Message) (d : ℕ) : Instance :=
  query D n x d (Recorder.labels D (S.record A) n x d)

theorem returned {W : Writer} (h : Implements (S.algorithm A) W)
    (n : ℕ) (x : Message) (d : ℕ) (hd : 2^Nat.clog 2 d = d) (r : ℕ)
    (ρ : JointOperator d r) :
    withBank (W.output (task D S A n x d).input) x d r ρ
      (Recorder.bank D (S.record A) n x d).blank (Recorder.fit D (S.record A) n x d hd) =
    some ((withReference (Simulator.channel D S A n x d hd) r).apply (jointToOperator ρ)) :=
  private_result D h n x d r ρ (Recorder.bank D (S.record A) n x d).blank
    (Recorder.fit D (S.record A) n x d hd)

end
end OwfCommit.PrintedCircuit
