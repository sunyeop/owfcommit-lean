import OwfCommit.Recording.Controller.Commands

/-! Connect the uniform single-site machines to the responder's inputs,
including rebasing of the adaptive history and of the selected slot. -/
namespace OwfCommit.RecorderControllerLocal

open RecorderControllerSetup RecorderControllerNative RecorderControllerGauges
open WordAlgorithmJoin (digits)
open WordAlgorithmSum (logTwo)
open RepairOperation (label route)
open RecorderControllerCodec (cell)
open ClassicalInteraction StackProgramCode WordAlgorithmCalc
open RecorderControllerErase RecorderControllerDriver ResponseSamplerData
open ResponseSamplerCodec (Codec)
open ResponseSamplerClock (Clock)
open WordAlgorithmHistory (History)
open PublicHashKey IndexedWireHash
open FairTapeMachine (WidthCode)
open TargetReductionMatrix (Num)
open RecorderControllerCodec (encode row)
open MeasuredProgramPlan (Plan)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {X : Type} {r n a b D k N z g l w : X → ℕ} {u : X → Word}
  {normal : ∀ x, (ProtocolGrid.schedule I.wire f).normal (n x) = true}
  {sign : X → Bool}
  (G : ∀ x, RootScheduledSetup.Parameters I f (n x) (normal x) (sign x) (a x))
  (B : ∀ x, Measurements (G x) (b x) (D x) (k x) (l x) (z x))
  (ctrl : ∀ x, (G x).circuit.Control → Word)

local notation "S" => ProtocolGrid.schedule I.wire f
local notation "Q" => (fun x => installed (G x) (b x))
local notation "E₀" => (fun x => RootTerminalEstimate.Label ((G x).precision (b x)))
local notation "seeds" => (fun x => TreeSourceExtraction.fingerprintBits (d (n x)) (b x))


variable (fit : ∀ x, RecorderControllerLocal.Fits (G x) (b x) (k x))
  (ok : Uniform G B ctrl r u)

include ok in
theorem gauges {Y : Type} {s : Y → ℕ} {v : Y → Word}
    (p : Y → X) (c : ∀ y, Fin ((S).componentsPred (n (p y))+1))
    (acc : Access r u s v p)
    (send : ∀ y, ℕ → Transcript → (G (p y)).circuit.Control →
        TrialSubspace.Run (Option (Message × (G (p y)).circuit.Control)) (2^D (p y)) (k (p y)) 1) :
    Gauges (fun y => G (p y)) c
      (fun y => (⟨assemble (G (p y)) (b (p y)) (B (p y)) (fit (p y)),send y⟩ :
        Pieces (G (p y)) (b (p y)) (D (p y)) (k (p y))
          (ticks (Q (p y)).T (l (p y)) (z (p y))) 1 (l (p y)) (z (p y))))
      (fun y => ctrl (p y)) s v (fun y => N (p y)) where
  capture := by
    intro Z t w a j history u i d _ J T U _ I'
    let q := fun y => p (a y)
    have R : Access r _ t w q := acc.trans d
    refine ⟨R.get ok.memory,R.get ok.width,R.get ok.stops,R.get ok.padded,
      logTwo d.fit (R.get ok.stops),logTwo d.fit (R.get ok.padded),R.get ok.bits,
      R.get ok.estimateTime,R.get ok.operationTime,ok.capture q j history u i R J T U I',?_⟩
    intro M t' v' h e c g H E C V

    exact ok.operation (fun i => q (h i)) (fun i => j (h i)) (fun i => history (h i))
      (fun i => u (h i)) (fun a' => i (h a')) e c g (R.trans H)
      (H.get J) (H.get T) (H.get U) (H.get I') E C V
  post := by
    intro Z t w a j history m u i d _ J T M U _ I'
    let q := fun y => p (a y)
    have R : Access r _ t w q := acc.trans d
    refine ⟨(fun _ => label),ok.root q j history m u i R J T M U I',?_⟩
    intro Y' r' u' h e H E
    exact ok.repair (fun i => q (h i)) (fun i => j (h i)) (fun i => history (h i))
      (fun i => m (h i)) (fun i => u (h i)) (fun a' => i (h a')) e (R.trans H)
      (H.get J) (H.get T) (H.get M) (H.get U) (H.get I') E

end
end OwfCommit.RecorderControllerLocal
