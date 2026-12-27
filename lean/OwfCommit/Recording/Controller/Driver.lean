import OwfCommit.Recording.Controller.Plan
import OwfCommit.Recording.ResponseSampler.Driver

/-! Assemble the recording and ordinary sender operations at each clock. -/
namespace OwfCommit.RecorderControllerDriver

open ClassicalInteraction Matrix ProverInstruments NativeSenderOpening
open HeavyParentInstrument PrivateStopping PublicHashKey
open RecorderControllerErase RecorderControllerLink RecorderControllerPlan
open MeasuredProgramPlan ResponseSamplerLink ResponseSamplerDriver
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {normal : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool}
  (Q : PublicModel.Recorder I f n normal sign)
  (c : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1))
  {D k N : ℕ}

local notation "Copy" => Fin ((ProtocolGrid.schedule I.wire f).copies.count n)
local notation "Row" => Fin Q.W → Option (Bits (F.width n))

structure Stages (D k : ℕ) where
  captureTime : ℕ
  sendTime : ℕ
  postTime : ℕ
  pre : ℕ → Transcript → Q.circuit.Control → Copy → Plan Bool D k
  send : ℕ → Transcript → Q.circuit.Control → Plan (Option (Message × Q.circuit.Control)) D k
  after : ℕ → Transcript → Message → Q.circuit.Control → Copy → Plan Row D k

variable (P : Stages Q D k)

def driver : Driver Q.circuit (Lists Q) D k where
  captureTime := P.captureTime
  sendTime := P.sendTime
  postTime := P.postTime
  capture j t ctrl L := capture Q c j L (P.pre j t ctrl)
  send := P.send
  post j t m ctrl L := postSend Q c j L (P.after j t m ctrl)

def ready (silent : Silent Q)
    (rel : ℕ → ResponseSamplerLink.Relation Q.circuit.memory D)
    (zero : ∀ j, rel j 0 0)
    (weaken : ∀ j A B, j < N → rel (j+1) A B → rel j A B)
    (pre : ∀ j, j < N → ∀ t ctrl i,
      sourceSite (I := I) (f := f) (normal := normal) c j = some i →
      Match (rel j) (rel (j+1)) (fun y => y.2.2.2.isSome)
        (P.pre j t ctrl i) P.captureTime (source Q i t ctrl))
    (send : ∀ j, j < N → ∀ t ctrl, Live (rel (j+1)) (rel (j+1)) id
      (P.send j t ctrl) P.sendTime (Program.send (Q.circuit.send j t ctrl)))
    (after : ∀ j, j < N → ∀ t m ctrl i, rootSite (I := I) (f := f) c j = some i →
      Match (rel (j+1)) (rel (j+1))
        (fun y => PreKeyInstrument.priorSlots (F := F) (n := n) some y)
        (P.after j t m ctrl i) P.postTime (root Q i t m ctrl)) :
    Ready (driver Q c P) (data Q c) (projected Q c) N where
  rel := rel
  zero := zero
  weaken := weaken
  post := post Q c
  installed := post_eq Q c
  capture j hj t ctrl v := RecorderControllerPlan.capture_live Q c j t ctrl v _
    (fun _ A B => weaken j A B hj) (zero _) (pre j hj t ctrl)
  send := send
  after j hj t m ctrl v := postSend_live Q c j silent t m ctrl v _
    (fun _ _ _ h => h) (after j hj t m ctrl)

end
end OwfCommit.RecorderControllerDriver
