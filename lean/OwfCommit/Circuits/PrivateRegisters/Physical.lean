import OwfCommit.Circuits.PrivateRegisters.Event
import OwfCommit.Circuits.PrivateRegisters.GraphFactor

/-!
# A generated selector, two fixed circuit algorithms and one reader

The selector reads only the binary private dimension. Its output
chooses the device and supplies its unary wire count. In particular,
the decoder is charged on every outcome, including a malformed slot.
-/
namespace OwfCommit.PrivateDimension

open ArgumentReduction ClassicalInteraction RelationExecution OutputChannel
open TranscriptCircuit (Subject Simulator Recorder slotsWidth slotsInput enlargedClock Allocation)
open CircuitSimulatorSource (tagCharge)
open TranscriptBuffer (Processor encode)
open StackProgramUnary (ones)
open NPRowCodec (encodeNat)
open CompiledViews (withReference)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 760000
set_option maxRecDepth 3300

variable {K R} (D : WitnessPreservingReduction K R)
  {H : Processor} (S : Simulator H) (A : Subject) (C : Selector)

def chosen (d : ℕ) : Subject :=
  if (C.answer (encodeNat d)).headD false then A else inactiveVerifier

def dimension (d : ℕ) := 2^((C.answer (encodeNat d)).tail.length)

theorem chosen_active {d : ℕ} (hd : 2^Nat.clog 2 d = d) :
    chosen A C d = A ∧ dimension C d = d := by
  simp [chosen,dimension,C.correct,selection_active hd,ones,hd]

theorem chosen_idle {d : ℕ} (hd : 2^Nat.clog 2 d ≠ d) :
    chosen A C d = inactiveVerifier ∧ dimension C d = 1 := by
  simp [chosen,dimension,C.correct,selection_idle hd]

theorem charged (n : ℕ) (x : Message) (d : ℕ) :
    time D S A C n x d =
      Simulator.time D S (chosen A C d) n x (dimension C d) + C.charge d := by
  by_cases hd : 2^Nat.clog 2 d = d
  · obtain ⟨u,v⟩ := chosen_active A C hd
    rw [time,charge,ite_eq_left hd,u,v]
  · obtain ⟨u,v⟩ := chosen_idle A C hd
    rw [time,charge,ite_eq_right hd,u,v]

variable (n : ℕ) (x : Message) (d : ℕ)

def Reads (O : Plan d) (V : Subject) (e : ℕ) : Prop :=
  ∀ j : Fin O.size, ∃ v : Fin (Recorder.labels D (S.record V) n x e), j.val = v.val ∧
    let b := Recorder.room D (S.record V) n x e
    let t := slotsWidth n b
    CircuitNP.decode ((S.reader.layout t).run (slotsInput n b v)) = encode (O.read j) ∧
    enlargedClock D (S.record V).coefficient (S.record V).degree (S.algorithm V) n x e +
      ((slotsInput n b v).length + S.reader.writer.fuel t + (S.reader.layout t).wireCount +
        ((S.reader.layout t).capacity+1) + (encode (O.read j)).length) +
      Allocation.sourceCharge D (S.allocate V) n x e + tagCharge S.tag x + C.charge d ≤
        time D S A C n x d

theorem reads :
    Reads D S A C n x d (plan D S A n x d) (chosen A C d) (dimension C d) := by
  by_cases hd : 2^Nat.clog 2 d = d
  · obtain ⟨u,v⟩ := chosen_active A C hd
    rw [plan,dite_eq_left hd,u,v]
    intro j
    refine ⟨j,rfl,Simulator.read_output D S A n x d j,?_⟩
    rw [charged,u,v]
    exact Nat.add_le_add_right (Simulator.count D S A n x d j) _
  · obtain ⟨u,v⟩ := chosen_idle A C hd
    rw [plan,dite_eq_right hd,u,v]
    intro j
    refine ⟨j,rfl,Simulator.read_output D S inactiveVerifier n x 1 j,?_⟩
    rw [charged,u,v]
    exact Nat.add_le_add_right (Simulator.count D S inactiveVerifier n x 1 j) _

theorem generated :
    FrontierCircuit.Simulation.Generated (S.algorithm (chosen A C d)) :=
  Simulator.generated S _

theorem bypass_exact (hd : 2^Nat.clog 2 d ≠ d) (r : ℕ) (σ : Operator (d*r)) :
    let O := plan D S A n x d
    (withReference (OutputChannel.discard d O.size) r).apply
      ((withReference O.channel r).apply σ) = σ := by
  rw [plan,dite_eq_right hd]
  exact bypass_discard_operator d r (Simulator.channel D S inactiveVerifier n x 1 one) σ

end
end OwfCommit.PrivateDimension
