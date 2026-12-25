import V19RecordProofConcrete
import V19RecordProofAdapt
import V19FlowProofExtend

/-! An ordinary send and initial preparation on the common workspace
used by both source and fresh-root measurement routines. -/
namespace OwfCommit.V19RecordProofPadded

open V19RecordProofConcrete (parameters)
open V19FlowProofExtend (extend)
open V19SlotProofValid (start size)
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

local notation "G" => parameters I f n h sign a P A
local notation "S" => V19Grid.schedule I.wire f

variable (b j g : ℕ) {k s l r : ℕ} (bound : A.gates.fuel n ≤ k)
  (U : Routines (parameters I f n h sign a P A) b (width A n+j+2+(g+2)) k s l r)

def ordinary (a₀ : ℕ) (t : Transcript) (u : Message) :
    Run (Option (Message × Message)) (size (width A n) j g) k 1 :=
  ⟨extend j g (V19SendProofPlan.send A n k a₀ t u),V19FlowProofExtend.bounded j g _
    (V19SendProofPlan.send_bounded A n k bound a₀ t u)⟩

def pieces : Pieces G b (width A n+j+2+(g+2)) k s 1 l r :=
  ⟨U,ordinary n A j g bound⟩

def operations := stages G b (pieces I f n h sign a P A b j g bound U)

abbrev embed : Fin (G).circuit.memory ↪ Fin (size (width A n) j g) :=
  start (p := width A n) rfl j g

local notation "e" => embed I f n h sign a P A j g

theorem valid (c : Fin ((S).componentsPred n+1)) (ok : Operational G b e U c) :
    Correct G b (pieces I f n h sign a P A b j g bound U) e c :=
  ⟨ok,fun a₀ _ t u => V19RecordProofAdapt.live e
    (V19FlowProofExtend.eval_extend j g (V19SendProofPlan.send A n k a₀ t u) 1)
    (V19SendProofLaw.live P A n k bound a₀ t u)⟩

def setup (k : ℕ) := extend j g (V19SendProofPlan.initial A n k)

include bound in
theorem setup_bound : Bounded (setup n A j g k) 1 :=
  V19FlowProofExtend.bounded j g _ (V19SendProofPlan.initial_bounded A n k bound)

theorem starts :
    Starts (rel G b (slice e) 0) (installed G b).circuit.initial (setup n A j g k) 1 :=
  V19RecordProofEntrance.starts G b (slice e) _
    (V19RecordProofAdapt.starts e (V19FlowProofExtend.start_zero (width A n) j g)
      (V19FlowProofExtend.eval_extend j g (V19SendProofPlan.initial A n k) 1)
      (V19SendProofStart.starts P A n k))

end
end OwfCommit.V19RecordProofPadded
