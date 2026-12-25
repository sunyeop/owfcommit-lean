import V19BootProofLoop
import V19BootProofChannel

/-! Replaying the transcript of a commitment exchanges one measured send
per interaction. The polynomial bounds on the observer also apply to
histories with zero probability. -/
namespace OwfCommit.V19BootProofRounds

open ClassicalInteraction ProverInstruments HamiltonianProtocol GraphInteraction
open ArgumentReduction RelationExecution
open V19BootProofScript (History Script readout probe)
open V19SharedOpeningProgram (Hardware Query Program adaptivePhysical adaptive guarded sourcePhysical
  uniformFamily uniformGenerators uniformGenerator_polynomial)
open V19UniformSender (memory width)
open V19SharedOpening (Word report observe decodeReport statementOutput)
open V19NPStreamRounds (bindLive relabel)
open V19BridgeProofPad (Correct)
open V19GateStreamPaddingOpening (load adaptive_eq)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

open V19BootProofChannel (channel)

variable {R : Relation} (A : Program R) (P : BitProtocol) (n : ℕ) (x : Message)
  (G : GraphInstance) (k j : ℕ)

local notation "H" => A.toHardware
local notation "D" => memory H n
local notation "U" => uniformFamily R
local notation "V" => (U).circuits A P n x G D
local notation "E" => Edge G.vertices
local notation "T" => Commitments G.vertices

variable (bound : A.gates.fuel n ≤ k)

variable (e : Edge G.vertices) (t : Commitments G.vertices) (r : Bits (P.receiverCoins n))

def send (s : Transcript) (c : Message) : Script D k (Option (Message × Message)) :=
  channel H n k (.send n ⟨x,G,j,t,c,D⟩ e s)

def append (s : Transcript) (answer : Option (Message × Message)) :
    Option (Transcript × Message) :=
  answer.map fun (m,c) => (s ++ [(m,P.reply n r s m)],c)

def exchange (_ : ℕ) (sc : Transcript × Message) : Script D k (Option (Transcript × Message)) :=
  (send A n x G k j e t sc.1 sc.2).map (append P n r sc.1)

def rounds (a : ℕ) (s : Transcript) (c : Message) :=
  Script.loop 1 (Script.step (exchange A P n x G k j e t r)) (some (s,c)) a

include bound

theorem send_run (s : Transcript) (c : Message) (ρ : State D) :
    (send A n x G k j e t s c).run 1 ρ =
      (V19HeavyParentInstrument.Program.send ((V).send j e t s c)).run ρ :=
  V19BootProofChannel.run H n k _ bound ρ

theorem valid (a : ℕ) (s : Transcript) (c : Message) :
    (rounds A P n x G k j e t r a s c).Valid := by
  apply Script.valid_loop
  intro i _ sc
  cases sc with
  | none => exact Script.valid_pure _
  | some sc => exact (V19BootProofChannel.valid H n k _ bound).map _

theorem run (a : ℕ) (s : Transcript) (c : Message) (ρ : State D) :
    (rounds A P n x G k j e t r a s c).run a ρ =
      (V19NPStreamRounds.rounds V P n j e t r a s c).run ρ := by
  induction a generalizing s c ρ with
  | zero =>
    rw [V19NPStreamRounds.rounds,V19HeavyParentInstrument.Program.run_pure]
    rfl
  | succ a ih =>
    let F := exchange A P n x G k j e t r
    have first := Script.loop_run_first 1 (Script.step F) (some (s,c)) a ρ
    simp only [Nat.mul_one] at first
    rw [rounds,first,V19NPStreamRounds.rounds,bindLive,V19HeavyParentInstrument.Program.run_continueWith]
    have eq : Script.step F 0 (some (s,c)) = (send A n x G k j e t s c).map (append P n r s) := rfl
    rw [eq,Script.map_run,send_run A P n x G k j bound,PMF.bind_map]
    apply congrArg (PMF.bind _)
    funext ⟨o,σ⟩
    rcases o with _ | ⟨m,c'⟩
    · have stop := Script.loop_run_none 1 F a σ
      rw [Nat.mul_one] at stop
      exact stop.trans (V19HeavyParentInstrument.Program.run_pure none σ).symm
    · exact ih _ _ _

end
end OwfCommit.V19BootProofRounds
