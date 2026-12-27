import OwfCommit.Circuits.Printing.Budget
import OwfCommit.Circuits.Printing.Compile

/-!
# A single length-uniform simulator for a fixed verifier and compiler

The public request goes into the basis input of a length-uniform
circuit. A classical routine determines the capacity for reading the
outcome. All auxiliary wires except the measured bank are discarded.
-/
namespace OwfCommit.PrintedCircuit.Static

open ArgumentReduction ClassicalInteraction
open TranscriptCircuit (Simulator Subject SlotsDecoder fit_statement unpad)
open PrivateDimension (front one inactiveVerifier plan reindexChannel)
open TranscriptBuffer (Processor)
open UniformDirectedCompiler (Compiler)
open CircuitSimulatorTrace (wires)
open CircuitSimulatorSource (act)
open TranscriptBridge (keep)
open CircuitFrames (unpack)
open UniformTuringMachine (computes_iff)
open WordAlgorithmCalc (Fits)
open WordAlgorithmGrowth (self)
open CompiledViews (withReference)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 340000
set_option maxRecDepth 2900

def bodyWriter (W : Writer) : Writer where
  output v := (unpack (W.output v)).2
  time := (computes_iff _).mpr (((computes_iff _).mp W.time).seq
    ((((computes_iff _).mp Reader.split.2).restrict W.output).raise W.bound))

def runClean (F : Family) (v x : Message) (d a r : ℕ) (ρ : JointOperator d r)
    (fit : 2^wires (roomDim x d a) = roomDim x d a) : Option (Operator ((d*2^a)*r)) :=
  (F.apply v (act (clean x d a) ρ)).map fun σ =>
    (withReference (keep d (StatementRegister.width x) (2^a)) r).apply
      ((withReference (unpad fit) r).apply (jointToOperator σ))

variable {W : Writer} {F : Family} {H : Processor}

theorem runClean_eq (h : Implements W F) (v x : Message) (d a r : ℕ)
    (ρ : JointOperator d r) (fit : 2^wires (roomDim x d a) = roomDim x d a)
    (U : Flat (wires (roomDim x d a))) (e : W.output v = U.packet.code) :
    runClean F v x d a r ρ fit = executeClean U.packet.code x d a r ρ fit := by
  dsimp only [runClean,executeClean]
  rw [h.exact v U e,eval_packet]

def capture (F : Family) (L : SlotsDecoder H) (b : Request) (B : ℕ)
    {r : ℕ} (ρ : JointOperator b.d r) : Option (Observation b.d r) :=
  let a := (b.n+1)^2*(B+2)
  if hd : 2^Nat.clog 2 b.d = b.d then
    (runClean F b.input b.x b.d a r ρ (fit_statement b.x hd (power_fit a))).map fun σ =>
      ⟨_,L.read b.n B,σ⟩
  else
    (runClean F b.input b.x 1 a (b.d*r) (front ρ) (fit_statement b.x one (power_fit a))).map
      fun σ => ⟨_,L.read b.n B,(reindexChannel b.d (2^a) r).apply σ⟩

variable {R : Relation} {D : Compiler R} {S : Simulator H} {A : Subject}
local notation "D₀" => D.toBinary.toReduction

theorem capture_eq (h : Implements (bodyWriter W) F) (E : Emits D S A W)
    (b : Request) {r} (ρ : JointOperator b.d r) :
    capture F S.reader b (W.capacity b) ρ = observe S.reader b (W.output b.input) ρ := by
  have e : (bodyWriter W).output b.input = output D S A b := congrArg Prod.snd (E.data b)
  rw [observe,Writer.capacity,E.data b]
  dsimp only [capture,executeDevice]
  by_cases hd : 2^Nat.clog 2 b.d = b.d
  · rw [roomOf,ite_eq_left hd,output,dite_eq_left hd]
    rw [output,dite_eq_left hd] at e
    rw [dite_eq_left hd,dite_eq_left hd]
    erw [runClean_eq h b.input b.x b.d (bankWidth D₀ S A b.n b.x b.d) r ρ
      (TranscriptCircuit.Recorder.fit D₀ (S.record A) b.n b.x b.d hd) (program D₀ S A b.n b.x b.d hd) e]
    rfl
  · rw [roomOf,ite_eq_right hd,output,dite_eq_right hd]
    rw [output,dite_eq_right hd] at e
    rw [dite_eq_right hd,dite_eq_right hd]
    erw [runClean_eq h b.input b.x 1 (bankWidth D₀ S inactiveVerifier b.n b.x 1) _ (front ρ)
      (TranscriptCircuit.Recorder.fit D₀ (S.record inactiveVerifier) b.n b.x 1 one) (program D₀ S inactiveVerifier b.n b.x 1 one) e]
    rfl

theorem captured (h : Implements (bodyWriter W) F) (E : Emits D S A W)
    (b : Request) {r} (ρ : JointOperator b.d r) :
    capture F S.reader b (W.capacity b) ρ =
      some (observePlan (plan D₀ S A b.n b.x b.d) ρ) :=
  (capture_eq h E b ρ).trans (E.joint b ρ)

end
end OwfCommit.PrintedCircuit.Static
