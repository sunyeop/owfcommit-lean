import V19CampaignProofHistory
import V19ResponderProofUniform
import V19TailProofCode
import V19JobProofSchedule





/-! Replaying the recorder up to the selected copy only needs the
encoded transcript and the current public control on output. -/
namespace OwfCommit.V19EarlyProof

open ClassicalInteraction NativeSenderOpening
open V19StackProofCode V19StackProofCompose
open V19RoutineProofRelease V19RoutineProofChoose V19RoutineProofFlush
open V19RoutineProofCalc V19RoutineProofJoin V19RoutineProofGrowth V19RoutineProofMul
open V19CircuitProofPacket (cat)
open V19RoutineProofScan (wrap)
open V19RoutineProofTrace (record)
open V19ResponderProofData (Access Serves)
open V19ResponderProofOption (encode byCode failed present)
open V19ResponderProofCompose (thenDo transform)
open V19ResponderProofDriver (Driver Record)
open V19ResponderProofCodec (Codec)
open V19PublicKey (Index)
open V19PadProofNormalize (Secure)
open V19FairTapeMachine (WidthCode)
open V19IndexedWireHash (Code)
open V19TargetProofSchedule (Num)
open V19SelectedSourceIH (copyStart)
open V19MarkedDecomposition (componentCopies)
open V19ResponderProofController (Controller)
open V19ResponderProofDispatch (codec)
open V19RecordProofErase (Lists data projected)
open V19OperationalPooledCHV V19CHVPrefixExecution
open GraphWire (frame)
open V19CampaignProofHistory (run step ticks)
open V19ResponderProofPost (total)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 2400
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] V19Grid.schedule V19Abort.rule

section Projection
variable {Y : Type} {r : Y → ℕ} {u : Y → Word}
    {C : Y → Circuit} {M : Y → Type}

def sendPoint {α : Type} (g : α → Word) (x : Transcript × α) :=
  frame (record x.1) ++ g x.2

theorem discard {a : ∀ y, Codec (C y) (M y)}
    {o : ∀ y, Option (Record (C y) (M y))} (fit : Fits r u)
    (H : Computes r u (fun y => encode (a y).state (o y))) :
    Computes r u (fun y => encode (sendPoint (a y).control)
      ((o y).map fun v => (v.1,v.2.1))) := by
  apply byCode (e := fun y => (a y).state) (o := o) fit H
  · intro W b v e D
    have input := fit.restrict b
    obtain ⟨T,L,_⟩ := V19ResponderProofCodec.state (a := fun i => a (b i)) (y := v) input D
    apply (present (f := fun i => ((v i).1,(v i).2.1))
      (e := fun i => sendPoint (a (b i)).control) input (cat input (wrap input T) L)).output
    intro i
    simp only [e,Option.map_some]
  · intro W b e
    exact (literal (fit.restrict b) [false]).output fun i => by simp only [e]; rfl

end Projection

variable {Y : Type} {r n p k a b : Y → ℕ} {u : Y → Word}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    {h : ∀ x, (V19Grid.schedule I.wire f).normal (n x) = true} {sign : Y → Bool}
    {T : ∀ x, Native I f (n x) (h x) (sign x) (a x) (b x)}
    {c : ∀ x, Fin ((V19Grid.schedule I.wire f).componentsPred (n x)+1)}
    {j : ∀ x, Fin ((V19Grid.schedule I.wire f).repetitionsPred (n x)+1)}
    {P : ∀ x, Driver (T x).recorder.circuit (Lists (T x).recorder) (2^p x) (k x)}
    {g : ∀ x, (T x).recorder.circuit.Control → Word}

local notation "S" => V19Grid.schedule I.wire f
local notation "i₀" => (fun x => componentCopies S (n x) (c x) (j x))
local notation "m₀" => (fun x => projected (T x).recorder (c x)
  (data (T x).recorder (c x)).initial)
local notation "V" => (fun x => V19CoinProofEarlier.width I f (n x) (i₀ x))
local notation "A" => (fun x => codec I f (n x) ((T x).recorder.W)
  (T x).recorder.circuit (g x))

variable (hf : Secure f) (C : Code I) (W : WidthCode d)
    (H : Controller r u I f n (fun x => (T x).recorder.W) g P)
    (B : Num r u (fun x => (c x).val)) (J : Num r u (fun x => (j x).val))

include C W H B J

theorem begin_code : Num r u (fun x => copyStart I.wire f (n x) (i₀ x)) :=
  V19JobProofEndpoint.start (i := i₀) C W H.fit H.size
    (V19TargetProofSelect.component f C W (c := c) (j := j) H.fit H.size B J)

theorem coin_code : Num r u V :=
  V19CoinProofEarlier.size (i := i₀) C W H.fit H.size
    (V19TargetProofSelect.component f C W (c := c) (j := j) H.fit H.size B J)

theorem ticks_code : Num r u (fun x => ticks (T x) (c x) (j x) (P x)) :=
  plus H.fit (number H.fit 1)
    (times H.fit (begin_code (T := T) (c := c) (j := j) C W H B J) (H.clock.block H.fit))

include hf

theorem step_serves {z : ∀ x, V19FreshParent.EarlierCases I.wire f (n x) (i₀ x)}
    (Z : Computes r u (fun x => List.ofFn ((V19CoinProofEarlier.z I f (n x) (i₀ x)).symm (z x)))) :
    Serves r u (fun x => step (T x) (c x) (j x) (P x) (z x))
      (fun x => copyStart I.wire f (n x) (i₀ x) * (P x).block)
      (fun x => encode (sendPoint (g x))) := by
  have idx := V19TargetProofSelect.component f C W (c := c) (j := j) H.fit H.size B J
  have width := (V19HashProofEval.widths C H.fit H.size).2.1
  have copies := (V19HonestProofPrograms.build f C W H.fit H.size).count
  have memory := V19RecordProofChoose.initial f (fun x => (T x).recorder) c H.fit copies H.slotsCode width

  let tapes := fun x => V19CampaignProofHistory.selectedTape (normal₀ := h x) (c x) (j x) (z x)
  have args : Computes r u (fun x => List.ofFn (tapes x)) := by
    apply (V19CoinProofEarlier.emit (normal := h) (i := i₀)
      (z := fun x => (V19CoinProofEarlier.z I f (n x) (i₀ x)).symm (z x))
      C W H.fit H.size idx Z).output
    intro x
    simp only [V19CoinProofEarlier.tape,Equiv.apply_symm_apply]
    rfl
  have Y₀ := begin_code (T := T) (c := c) (j := j) C W H B J
  have D := V19ResponderProofController.prior (c := c) (z := tapes) (m := m₀)
    H hf C W args Y₀
    (fun x => V19CampaignProofHistory.earlier_bound (normal₀ := h x) (c x) (j x)) B memory
  apply transform (fun _ v => v.map (fun x => (x.1,x.2.1))) D
  intro X t w l q J₀ U
  exact discard (a := fun y => A (l y)) (o := q) J₀.fit U

theorem run_serves (memory : Num r u p) :
    Serves r u (fun x => run (T x) (c x) (j x) (P x))
      (fun x => ticks (T x) (c x) (j x) (P x))
      (fun x => encode (sendPoint (g x))) := by
  have widths := coin_code (T := T) (c := c) (j := j) C W H B J
  have draws := V19TailProofCoins.serves H.fit memory H.clock.width widths
  let route := fun x => V19CoinProofEarlier.z I f (n x) (i₀ x)
  have fromCoins : Serves r u
      (fun x => V19ResponderProofLocal.map (V19TailProofCoins.draw (p x) (k x) (V x)) (route x))
      (fun _ => 1) (fun x y => List.ofFn ((route x).symm y)) := by
    apply transform (fun x => route x) draws
    intro X s v l w J₀ code
    simpa only [Equiv.symm_apply_apply] using code
  apply thenDo (m := fun x => copyStart I.wire f (n x) (i₀ x) * (P x).block)
    (fun x => step (T x) (c x) (j x) (P x)) fromCoins H.clock.width (number H.fit 1)
  intro X s v l w J₀ _ _ code
  exact step_serves (T := fun x => T (l x)) (c := fun x => c (l x)) (j := fun x => j (l x))
    hf C W (H.pull J₀) (J₀.get B) (J₀.get J) code

end
end OwfCommit.V19EarlyProof
