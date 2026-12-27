import OwfCommit.Circuits.Ancillas.Watch

/-!
# Three verifier interfaces for the external observer

No correspondence field is supplied by a caller. The equality with a
generated device is proved separately for each interface, with an
arbitrary additional classical log already present in the experiment.
-/
namespace OwfCommit.TranscriptCircuit

open ClassicalInteraction HamiltonianProtocol VerifiedSimulation
open FrontierCircuit (Device)
open CircuitModel (SameChannel)
open TranscriptBridge (real observed programs Update)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
set_option maxRecDepth 3300

inductive Subject where
  | device (D : Device)
  | adaptive (A : AdaptiveVerifier.Family)
  | fresh (A : FreshAncilla.Family)

namespace Subject

def system : Subject → NativePrograms
  | .device _ => Device.programs
  | .adaptive _ => AdaptiveVerifier.programs
  | .fresh _ => FreshAncilla.programs

def verifier : (A : Subject) → A.system.Verifier
  | .device D => D
  | .adaptive A => A
  | .fresh A => A

def target : Subject → Device
  | .device D => D
  | .adaptive A => A.target
  | .fresh A => A.target

theorem repeated (A : Subject) (P : BitProtocol) (n h : ℕ) (G : Graph h) (C : Cycle h)
    (d : ℕ) {m : ℕ} (δ : Update m) :
    SameChannel
      (real (programs A.system) (observed A.system A.verifier d δ) P n h G C (d*m))
      (real (programs Device.programs) (observed Device.programs A.target d δ) P n h G C (d*m)) := by
  cases A with
  | device _ => intro r ρ; rfl
  | adaptive A => exact AdaptiveVerifier.Watch.repeated A P n h G C d δ
  | fresh A => exact FreshAncilla.watch P A n h G C d δ

end Subject
end
end OwfCommit.TranscriptCircuit
