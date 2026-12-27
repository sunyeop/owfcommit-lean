import OwfCommit.Recording.Controller.Erase
import OwfCommit.Recording.Controller.Link

/-! Classical routing for recording instruments on the sender register. -/
namespace OwfCommit.RecorderControllerPlan

open ClassicalInteraction Matrix ProverInstruments NativeSenderOpening
open HeavyParentInstrument PrivateStopping PublicHashKey
open RecorderControllerErase RecorderControllerLink SourceInstrument
open MeasuredProgramPlan ResponseSamplerLocal ResponseSamplerLink
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.OrderedRecorder.postAction from OwfCommit.Binding.Ordered.OrderedRecorder
open private OwfCommit.RawSource.physicalOps OwfCommit.RawSource.rawRoot from OwfCommit.Extraction.RawSource

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {normal : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool}
  (Q : PublicModel.Recorder I f n normal sign)
  (c : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1))
  {D k u : ℕ} (j : ℕ)

local notation "A" => ProtocolGrid.schedule I.wire f
local notation "Clk" => OrderedRecorder.SourceClock.native I.wire f n normal
local notation "RawOps" => OwfCommit.RawSource.physicalOps A n Q.ops
local notation "Copy" => Fin ((A).copies.count n)
local notation "S₀" => sourceSite (I := I) (f := f) (normal := normal) c j
local notation "R₀" => rootSite (I := I) (f := f) c j
local notation "Row" => Fin Q.W → Option (Bits (F.width n))

def capture (L : Lists Q) (active : Copy → Plan Bool D k) :
    Plan (Option (Lists Q)) D k :=
  match S₀ with
  | none => constant (some L)
  | some i => ResponseSamplerLocal.map (active i) (fun yes => if yes then some L else none)

def postSend (L : Lists Q) (active : Copy → Plan Row D k) :
    Plan (Option (Lists Q)) D k :=
  match R₀ with
  | none => constant (some L)
  | some i => ResponseSamplerLocal.map (active i) (fun row => some (Function.update L i row))

theorem capture_bounded (L : Lists Q) (active : Copy → Plan Bool D k)
    (ok : ∀ i, S₀ = some i → Bounded (active i) u) :
    Bounded (capture Q c j L active) u := by
  unfold capture
  cases h : S₀ with
  | none => exact bounded_constant _ _
  | some i => exact bounded_map _ _ _ (ok i h)

theorem postSend_bounded (L : Lists Q) (active : Copy → Plan Row D k)
    (ok : ∀ i, R₀ = some i → Bounded (active i) u) :
    Bounded (postSend Q c j L active) u := by
  unfold postSend
  cases h : R₀ with
  | none => exact bounded_constant _ _
  | some i => exact bounded_map _ _ _ (ok i h)

variable {R S : ResponseSamplerLink.Relation Q.circuit.memory D}

def source (i : Copy) (t : Transcript) (ctrl : Q.circuit.Control) :=
  SourceInstrument.instrument (T := Q.T) (RawSource.withoutHeavy (Q.ops i t ctrl)) true

def root (i : Copy) (t : Transcript) (m : Message) (ctrl : Q.circuit.Control) :=
  (Q.base i t m ctrl (Q.initial i)).liveStopped Q.W

theorem capture_live (t : Transcript) (ctrl : Q.circuit.Control)
    (mem : (data Q c).Memory) (active : Copy → Plan Bool D k)
    (idle : S₀ = none → ∀ U V, S U V → R U V) (zero : S 0 0)
    (ok : ∀ i, S₀ = some i → Match R S (fun y => y.2.2.2.isSome)
      (active i) u (source Q i t ctrl)) :
    Live R S (fun x => projected Q c x.2) (capture Q c j (projected Q c mem) active) u
      (Program.send ((data Q c).capture j t ctrl mem)) := by
  change Live _ _ _ _ _ (Program.send
    (SourceAbort.capture (F := F) (C := Q.circuit) (W := Q.W) (T := Q.T)
      A n Clk (componentActive A n c) RawOps j t ctrl mem))
  unfold capture SourceAbort.capture sourceSite
  cases h : OrderedRecorder.sourceAt A n Clk j with
  | none =>
    exact idle_live _ _ (idle (by unfold sourceSite; rw [h]; rfl))
  | some i =>
    cases on : componentActive A n c i with
    | false =>
      simp only [on,Bool.false_eq_true,ite_false,Option.filter]
      exact idle_live _ _ (idle (by unfold sourceSite; rw [h]; simp [Option.filter,on]))
    | true =>
      simp only [on,ite_true,Option.filter]
      refine guarded_live (projected Q c) _ (projected Q c mem) ?_ ?_ zero
      unfold SourceInstrument.orderedSource SourceInstrument.orderedInstrument
      exact (ok i (by unfold sourceSite; rw [h]; simp [Option.filter,on])).read _ (fun _ => rfl)
      exact fun _ => rfl

theorem postSend_live (silent : Silent Q) (t : Transcript) (m : Message)
    (ctrl : Q.circuit.Control) (mem : (data Q c).Memory) (active : Copy → Plan Row D k)
    (idle : R₀ = none → ∀ U V, S U V → R U V)
    (ok : ∀ i, R₀ = some i →
      Match R S (fun y => PreKeyInstrument.priorSlots (F := F) (n := n) some y)
        (active i) u (root Q i t m ctrl)) :
    Live R S (fun x => projected Q c x.2) (postSend Q c j (projected Q c mem) active) u
      (Program.send (post Q c j t m ctrl mem)) := by
  unfold postSend post OwfCommit.OrderedRecorder.postAction rootSite
  cases h : scheduled A n (j+1) with
  | none => exact idle_live _ _ (idle (by unfold rootSite; rw [h]; rfl))
  | some i =>
    cases on : componentActive A n c i with
    | false =>
      simp only [on,Bool.false_eq_true,ite_false,Option.filter]
      exact idle_live _ _ (idle (by unfold rootSite; rw [h]; simp [Option.filter,on]))
    | true =>
      simp only [on,ite_true,Option.filter]
      unfold OwfCommit.RawSource.rawRoot
      rw [silent i t m ctrl]
      exact RecorderControllerLink.capture_live _ _ (fun row => Function.update (projected Q c mem) i row)
        (ok i (by unfold rootSite; rw [h]; simp [Option.filter,on])) (fun _ => rfl)

end
end OwfCommit.RecorderControllerPlan
