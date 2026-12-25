import V19RecordProofRoutines
import V19RecordProofEntrance
import V19SendProofLaw
import V19SendProofStart
import V19EndProofDilation

/-! Insert the registered sender, its basis preparation and its one-word
send into the recorder. Neither operation requires a retained-bank circuit. -/
namespace OwfCommit.V19RecordProofConcrete

open ClassicalInteraction NativeSenderOpening ProverInstruments V19PublicKey
open V19FlowProofPlan V19RecordProofSetup V19RecordProofNative V19RecordProofDriver
open V19ResponderProofMass V19SendProofPlan
open V19GaugeProof (Run)
open V19UniformSender (width memory interpreter)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (n : ℕ) (h : (V19Grid.schedule I.wire f).normal n = true) (sign : Bool) (a : ℕ)
  (P : BitProtocol) (A : V19UniformSender.Program)

abbrev parameters :=
  V19PhysicalSender.parameters I f n h sign a
    (interpreter.circuit P A n) (V19EndProofDilation.implementation P A n)

local notation "G" => parameters I f n h sign a P A
local notation "S" => V19Grid.schedule I.wire f

variable (b : ℕ) {k s l r : ℕ} (bound : A.gates.fuel n ≤ k)
  (U : Routines (parameters I f n h sign a P A) b (width A n) k s l r)

def ordinary (j : ℕ) (t : Transcript) (u : Message) :
    Run (Option (Message × Message)) (memory A n) k 1 :=
  ⟨V19SendProofPlan.send A n k j t u,V19SendProofPlan.send_bounded A n k bound j t u⟩

def pieces : Pieces G b (width A n) k s 1 l r :=
  ⟨U,ordinary n A bound⟩

def operations := stages G b (pieces I f n h sign a P A b bound U)

abbrev embed : Fin (G).circuit.memory ↪ Fin (memory A n) := Function.Embedding.refl _

local notation "e" => embed I f n h sign a P A

theorem valid (c : Fin ((S).componentsPred n+1)) (ok : Operational G b e U c) :
    Correct G b (pieces I f n h sign a P A b bound U) e c :=
  ⟨ok,fun j _ t u => V19SendProofLaw.live P A n k bound j t u⟩

theorem starts :
    Starts (rel G b (slice e) 0) (installed G b).circuit.initial
      (V19SendProofPlan.initial A n k) 1 :=
  V19RecordProofEntrance.starts G b (slice e) _ (V19SendProofStart.starts P A n k)

end
end OwfCommit.V19RecordProofConcrete
