import OwfCommit.Arguments.OpeningDevices.Core
import OwfCommit.Recording.SourceMeter.Query
import OwfCommit.Extraction.CandidateCheck.ReadyView

/-! Compile the source meter and the acceptance bit for every
saved score. The trial stores the two labels and the answer. -/
namespace OwfCommit.OpeningDevice

open ClassicalInteraction PublicHashKey RecorderControllerConcrete
open MeasuredProgramPlan (Plan Bounded)
open MeasuredProgramSpec (record)
open RecorderControllerSetup (installed rel)
open RecorderControllerNative (slice)
open TrialWireValid (start)
open ResponseSamplerLink (Final)
open ResponseSamplerData (Access Serves)
open RecorderControllerBudget (Budget)
open HonestSuffixCode (Point point)
open ThresholdParameters (output)
open TreeSourceExtraction (pivots)
open ProtectedMiss (sitesAt)
open SenderMachine (width)
open OperationalPooledCHV NativeIHSource InteractiveHashing
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin
open WordAlgorithmHistory (History)
open ChoiceCircuitCodec (save)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 950000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ProtocolGrid.schedule FiniteGateCompiler.precision
  PublicModelSchedule.trials RepairOperation.ipull TrialSubspace.Bank.Factors


open TreeSourceExtraction (fingerprintBits)
open ProtectedMiss (indicesAt)
open WordAlgorithmMul
open RecorderControllerProgram (Devices Generates Allocation)
open FiniteGateSet (basis)
open CandidateCheck (checkedRead fullAnswer)
open ResponseSamplerLabel (code)
open HeavyFreshTrial (Opened)
open TrialSubspace (sourceAccept Same)
open TrialSubspace.Bank (Factors)
open AdaptiveTrialData (Tagged)
open HeavySourceEstimate (estimator)

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    {A : SenderMachine.Program} {sign : Bool} {a : ℕ}
    {X : Type} {r n b L : X → ℕ} {u : X → Word}
    (D : ∀ x, Task I f A sign a (n x) (b x))


open TrialWireFinalWire (bank)
open AdaptiveTrialData (Built Device)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)

abbrev LocalCode (D : ∀ x, Task I f A sign a (n x) (b x)) (L : X → ℕ) :=
  ∀ z : Slots D L, Device (sender A n z.query.x) (capacity n b z.query.x)

def Records (U : LocalCode D L) :=
  ∀ z : Slots D L, ∃ J,
    Factors (bank (D z.query.x).G) J
      (RecorderControllerNative.trial (D z.query.x).G (b z.query.x)
        (D z.query.x).copy z.query.val.1 z.query.val.2) ∧
    Tagged (U z) rfl J (fields D z)

variable {v : Query L → Word} {w : Slots D L → Word}

structure Factory (D : ∀ x, Task I f A sign a (n x) (b x)) (r : X → ℕ) (u : X → Word)
    (L : X → ℕ) where
  query : Query L → Word
  slot : Slots D L → Word
  devices : Systems D L
  frame : Packed r u query
  indices : Local r query slot
  generated : Generates devices r u query slot
  correct : Certified D devices

variable (H : Public D r u L) (S : Counts D r u)

include H S in
theorem cells : Num r u (capacity n b) := by
  have width := plus H.fit (plus H.fit S.output H.width) (number H.fit 1)
  exact plus H.fit (plus H.fit width width) (plus H.fit H.size (number H.fit 1))

include H S in
theorem build
    (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d)
    (trial : ∀ {v : Query L → Word} {w : Slots D L → Word}, Packed r u v → Local r v w →
      ∃ U : LocalCode D L, Built (cost r) w U ∧ Records D U) :
    Nonempty (Factory D r u L) := by
  obtain ⟨v,P⟩ := Query.pack H.fit H.scale H.bound
  have E : Num r u (count (digitsOf D)) :=
    plus H.fit (times H.fit (number H.fit 2) (plus H.fit S.pairs (number H.fit 1))) (number H.fit 1)
  obtain ⟨z,Z⟩ := Slot.pack P H.scale E S.padded S.seed
  have M := (SenderCircuitUniform.sizes A H.fit H.size).1
  obtain ⟨U,B,Uok⟩ := trial P Z
  obtain ⟨J,A',Jok⟩ := SourceMeterQuery.source I f A sign hf C W
    (fun x => (D x).normal) (fun x => (D x).copy) H.scale H.size H.copy P
  obtain ⟨V,R,Vok⟩ := SourceMeterQuery.tests (p := sender A n) (w := digitsOf D)
    (fuel := repairTime D) J A' P Z H.scale M S.pairs S.precision
  exact ⟨v,z,⟨J,U,V⟩,P,Z,⟨M,cells D H S,P.base,Z.base,A',B,R⟩,⟨Jok,Uok,Vok⟩⟩

open ResponseSamplerView (View)
open CandidateCheckReadyView (none_code uniform)

variable (P : Packed r u v) (O : Local r v w)

include P O H in
theorem off :
    Computes (cost r) w (fun z => List.ofFn (fields D z none)) := by
  have U := P.base.trans O.base
  exact none_code (b := fun z : Slots D L => b z.query.x)
    (fun z : Slots D L => (D z.query.x).G) (fun z => (D z.query.x).c)
    (fun z => (D z.query.x).j) (fun z => (D z.query.x).pick)
    (fun z => (D z.query.x).tape) (s := fun z => z.site) (g := fun z => z.seed)
    (target := fun z => (D z.query.x).target) U.fit (U.get H.size) (U.get H.width)

include P O H in
theorem visible
    (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d)
    {Y : Type} {s : Y → ℕ} {ctrl : Y → Word} (p : Y → Slots D L)
    (y : ∀ i, Opened I f (n (p i).query.x)) (A' : Access (cost r) w s ctrl p)
    (Y' : View I f s ctrl (fun i => n (p i).query.x) y) :
    Computes s ctrl (fun i => List.ofFn (fields D (p i) (y i))) := by
  let f₀ := fun i => (p i).query.x
  have U := (P.base.trans O.base).trans A'
  exact uniform (b := fun i => b (f₀ i)) (fun i => (D (f₀ i)).G)
    (fun i => (D (f₀ i)).c) (fun i => (D (f₀ i)).j)
    (fun i => (D (f₀ i)).pick) (fun i => (D (f₀ i)).tape)
    (s := fun i => (p i).site) (g := fun i => (p i).seed)
    (target := fun i => (D (f₀ i)).target) (v := y)
    hf C W U.fit (U.get H.size) (U.get H.component) (U.get H.site)
    (U.get H.tape) (U.get H.width) (A'.get O.site) (A'.get O.tape) (U.get H.target) Y'

end
end OwfCommit.OpeningDevice
