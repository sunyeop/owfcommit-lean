import OwfCommit.Recording.Construction.History
import OwfCommit.Recording.ResponseSampler.Uniform
import OwfCommit.Extraction.HonestSuffix.Code
import OwfCommit.Extraction.JobIntervals.Schedule





/-! Replaying the recorder up to the selected copy only needs the
encoded transcript and the current public control on output. -/
namespace OwfCommit.PrefixCircuit

open ClassicalInteraction NativeSenderOpening
open StackProgramCode StackProgramCompose
open WordAlgorithmRelease WordAlgorithmChoose WordAlgorithmFlush
open WordAlgorithmCalc WordAlgorithmJoin WordAlgorithmGrowth WordAlgorithmMul
open GateArithmeticPacket (cat)
open WordAlgorithmScan (wrap)
open WordAlgorithmTrace (record)
open ResponseSamplerData (Access Serves)
open ResponseSamplerOption (encode byCode failed present)
open ResponseSamplerCompose (thenDo transform)
open ResponseSamplerDriver (Driver Record)
open ResponseSamplerCodec (Codec)
open PublicHashKey (Index)
open LengthNormalization (Secure)
open FairTapeMachine (WidthCode)
open IndexedWireHash (Code)
open TargetReductionSchedule (Num)
open SelectedSourceIH (copyStart)
open MarkedDecomposition (componentCopies)
open ResponseSamplerController (Controller)
open ResponseSamplerDispatch (codec)
open RecorderControllerErase (Lists data projected)
open OperationalPooledCHV CHVPrefixExecution
open GraphWire (frame)
open RecorderConstructionHistory (run step ticks)
open ResponseSamplerPost (total)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 2400
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ProtocolGrid.schedule ExchangeGrammar.rule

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
    obtain ⟨T,L,_⟩ := ResponseSamplerCodec.state (a := fun i => a (b i)) (y := v) input D
    apply (present (f := fun i => ((v i).1,(v i).2.1))
      (e := fun i => sendPoint (a (b i)).control) input (cat input (wrap input T) L)).output
    intro i
    simp only [e,Option.map_some]
  · intro W b e
    exact (literal (fit.restrict b) [false]).output fun i => by simp only [e]; rfl

end Projection

variable {Y : Type} {r n p k a b : Y → ℕ} {u : Y → Word}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    {h : ∀ x, (ProtocolGrid.schedule I.wire f).normal (n x) = true} {sign : Y → Bool}
    {T : ∀ x, Native I f (n x) (h x) (sign x) (a x) (b x)}
    {c : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).componentsPred (n x)+1)}
    {j : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred (n x)+1)}
    {P : ∀ x, Driver (T x).recorder.circuit (Lists (T x).recorder) (2^p x) (k x)}
    {g : ∀ x, (T x).recorder.circuit.Control → Word}

local notation "S" => ProtocolGrid.schedule I.wire f
local notation "i₀" => (fun x => componentCopies S (n x) (c x) (j x))
local notation "m₀" => (fun x => projected (T x).recorder (c x)
  (data (T x).recorder (c x)).initial)
local notation "V" => (fun x => SourceCoinsEarlier.width I f (n x) (i₀ x))
local notation "A" => (fun x => codec I f (n x) ((T x).recorder.W)
  (T x).recorder.circuit (g x))

variable (hf : Secure f) (C : Code I) (W : WidthCode d)
    (H : Controller r u I f n (fun x => (T x).recorder.W) g P)
    (B : Num r u (fun x => (c x).val)) (J : Num r u (fun x => (j x).val))

include C W H B J

theorem begin_code : Num r u (fun x => copyStart I.wire f (n x) (i₀ x)) :=
  SourceJobEndpoint.start (i := i₀) C W H.fit H.size
    (TargetReductionSelect.component f C W (c := c) (j := j) H.fit H.size B J)

theorem coin_code : Num r u V :=
  SourceCoinsEarlier.size (i := i₀) C W H.fit H.size
    (TargetReductionSelect.component f C W (c := c) (j := j) H.fit H.size B J)

theorem ticks_code : Num r u (fun x => ticks (T x) (c x) (j x) (P x)) :=
  plus H.fit (number H.fit 1)
    (times H.fit (begin_code (T := T) (c := c) (j := j) C W H B J) (H.clock.block H.fit))

include hf

theorem step_serves {z : ∀ x, FreshParent.EarlierCases I.wire f (n x) (i₀ x)}
    (Z : Computes r u (fun x => List.ofFn ((SourceCoinsEarlier.z I f (n x) (i₀ x)).symm (z x)))) :
    Serves r u (fun x => step (T x) (c x) (j x) (P x) (z x))
      (fun x => copyStart I.wire f (n x) (i₀ x) * (P x).block)
      (fun x => encode (sendPoint (g x))) := by
  have idx := TargetReductionSelect.component f C W (c := c) (j := j) H.fit H.size B J
  have width := (IndexedHashCircuitEval.widths C H.fit H.size).2.1
  have copies := (HonestImplementationPrograms.build f C W H.fit H.size).count
  have memory := RecorderControllerChoose.initial f (fun x => (T x).recorder) c H.fit copies H.slotsCode width

  let tapes := fun x => RecorderConstructionHistory.selectedTape (normal₀ := h x) (c x) (j x) (z x)
  have args : Computes r u (fun x => List.ofFn (tapes x)) := by
    apply (SourceCoinsEarlier.emit (normal := h) (i := i₀)
      (z := fun x => (SourceCoinsEarlier.z I f (n x) (i₀ x)).symm (z x))
      C W H.fit H.size idx Z).output
    intro x
    simp only [SourceCoinsEarlier.tape,Equiv.apply_symm_apply]
    rfl
  have Y₀ := begin_code (T := T) (c := c) (j := j) C W H B J
  have D := ResponseSamplerController.prior (c := c) (z := tapes) (m := m₀)
    H hf C W args Y₀
    (fun x => RecorderConstructionHistory.earlier_bound (normal₀ := h x) (c x) (j x)) B memory
  apply transform (fun _ v => v.map (fun x => (x.1,x.2.1))) D
  intro X t w l q J₀ U
  exact discard (a := fun y => A (l y)) (o := q) J₀.fit U

theorem run_serves (memory : Num r u p) :
    Serves r u (fun x => run (T x) (c x) (j x) (P x))
      (fun x => ticks (T x) (c x) (j x) (P x))
      (fun x => encode (sendPoint (g x))) := by
  have widths := coin_code (T := T) (c := c) (j := j) C W H B J
  have draws := HonestSuffixCoins.serves H.fit memory H.clock.width widths
  let route := fun x => SourceCoinsEarlier.z I f (n x) (i₀ x)
  have fromCoins : Serves r u
      (fun x => ResponseSamplerLocal.map (HonestSuffixCoins.draw (p x) (k x) (V x)) (route x))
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
end OwfCommit.PrefixCircuit
