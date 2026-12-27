import OwfCommit.Recording.ResponseSampler.Nested

/-! One fixed-length fair tape supplies the public selectors, all receiver coins, and the recording slot. -/
namespace OwfCommit.ResponseSamplerPacked

open Filter NativeTargetHash
open PublicHashKey (Index)
open FairTapeMachine (Code append WidthCode)
open UniformInverter (backend)
open LengthPreservingHashRead (observe)
open scoped Classical ENNReal

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open ProverInstruments HeavyParentInstrument UniformCollision
open UniformCollisionBackend ResponseSamplerTrial
open PendingSelection (decodePosition)
open PermutationDecoder (binary)

open ResponseSamplerBranch (Choose)
open ResponseSamplerNested (atCopy splitDraw nested)
open PrivateStopping (Recording)
open UniformCollisionPublic (compile)
open NativeSenderOpening (Circuit)
open PooledInverterInstrument (Component)
open PooledInverterSynthesis (decode)
open TwoPhaseCommitment (splitTape)

variable {d : ℕ → ℕ} {F : Family} (I : Index F) (f : FunctionFamily d)
private abbrev S := ProtocolGrid.schedule I.wire f

abbrev coins (n w : ℕ) := PooledInverterSynthesis.width I f n +
  ((S I f).copies.receiverCoins n + w)

variable (C : Circuit) (R : PublicStop.Rule) (n w : ℕ) (D : Component I f n → Recording C)
    (slots : (c : Component I f n) → (D c).Memory → PreKeyRecorder.Lists F (S I f) n (2^w))
    (dummy : Bits (F.width n)) (L : InstrumentReflection.Implementation C) (negate : Bool)
    (positive : 1 ≤ n) (blank : Fin C.memory) (feed : Choose F n)

def dispatch (t : Bits (coins I f n w)) : Program (Option (Bits (pairWidth F n))) C.memory :=
  let fields := splitTape (PooledInverterSynthesis.width I f n) _ t
  let parts := splitTape ((S I f).copies.receiverCoins n) w fields.2
  (decode I f n fields.1).elim (Program.pure none _) fun p =>
    atCopy I f C R n w D slots dummy L negate positive blank feed p.1 p.2 parts.1 parts.2

theorem draw :
    joint (compile I f C R n w D slots dummy L negate positive blank) feed =
      (PMF.uniformOfFintype (Bits (coins I f n w))).bind fun t =>
        ((dispatch I f C R n w D slots dummy L negate positive blank feed t).run C.initial).map
          Prod.fst := by
  rw [nested]
  let M := fun (t : PooledInverterSynthesis.Tape I f n) (a : Bits ((S I f).copies.receiverCoins n + w)) =>
    let p := splitTape ((S I f).copies.receiverCoins n) w a
    (((decode I f n t).elim (Program.pure none C.memory) fun z =>
      atCopy I f C R n w D slots dummy L negate positive blank feed z.1 z.2 p.1 p.2).run C.initial).map
        Prod.fst
  refine Eq.trans ?_ (splitDraw M)
  apply congrArg (PMF.bind _)
  funext t
  unfold M
  cases decode I f n t with
  | none => simp [Program.run_pure,PMF.pure_map]
  | some p =>
    exact splitDraw (fun a b =>
      ((atCopy I f C R n w D slots dummy L negate positive blank feed
        p.1 p.2 a b).run C.initial).map Prod.fst)

end
end OwfCommit.ResponseSamplerPacked
