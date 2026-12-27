import OwfCommit.Arguments.OpeningDevices.Source

/-! Common budgets for both tagged circuits and the scheduler. -/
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
  PublicModelSchedule.trials RepairOperation.ipull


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



open RecorderControllerProgram (Sized)
open WordAlgorithmSum (logTwo)
open RepairOperation (stop_power slot_power)

variable {D} (F₀ : Factory D r u L)
  (H : Public D r u L) (S : Counts D r u)

def Needs (x : X) (j g k : ℕ) : Prop :=
  Sized F₀.devices x j g k ∧
  FitsTable (sender A n x) (seeds d n b x) (Nat.clog 2 (attempts D x))
    (attempts D x) (Nat.clog 2 (padded D x)) j g k

include H S in
theorem common : Budget r u (Needs F₀) :=
  (RecorderControllerProgram.budget F₀.devices F₀.generated H.fit H.scale).join
    (register_budget H.fit F₀.generated.memory S.seed
      (logTwo H.fit S.count) S.count (logTwo H.fit S.padded)) H.fit

variable {l g k : X → ℕ} (B : ∀ x, Needs F₀ x (l x) (g x) (k x))

include B in
theorem allocated : Allocation F₀.devices l g k :=
  ⟨fun x => (B x).1,fun x => (B x).2.left,fun x => (B x).2.right⟩

def shape :
    Shape (sender A n) n b (attempts D) (padded D) (seeds d n b) l g k where
  position x := Nat.clog 2 (attempts D x)
  pos x := stop_power I f (n x) a
  slot x := Nat.clog 2 (padded D x)
  slots x := slot_power I f (n x)
  room x := (B x).2.room
  seed x := (B x).2.seed
  stop x := (B x).2.stop
  tape x := (B x).2.tape

def layout := table (allocated F₀ B) (shape F₀ B) (targetAt D) (repairTime D)

def machine := dispatch (L := L) (p := sender A n) (j := l) (g := g) (k := k)
    (T := attempts D) (m := padded D) (e := count (digitsOf D)) (s := seeds d n b)
    (n := n) (b := b) (t := fun x => durationOf (digitsOf D x)) (fuel := repairTime D)
    (sites := fun x => sitesAt I f (n x)) (layout F₀ B) (fun x => (D x).pick)

theorem machine_bound (x : X) (q : Point) :
    Bounded (machine F₀ B x q) (D x).time :=
  dispatch_bound (L := L) (p := sender A n) (j := l) (g := g) (k := k)
    (T := attempts D) (m := padded D) (e := count (digitsOf D)) (s := seeds d n b)
    (n := n) (b := b) (t := fun x => durationOf (digitsOf D x)) (fuel := repairTime D)
    (sites := fun x => sitesAt I f (n x)) (layout F₀ B) (fun x => (D x).pick) x q

variable (J : Num r u l) (G : Num r u g) (K : Num r u k)

include H S J G K in
theorem installed_inputs :
    Inputs (scale r) F₀.query (layout F₀ B) := by
  have C : Num r u (fun x => ResponseSamplerLabel.width (n x) (b x)) :=
    plus H.fit (plus H.fit S.output H.width) (number H.fit 1)
  exact inputs (allocated F₀ B) (shape F₀ B) (targetAt D) F₀.indices F₀.generated
    ⟨H.size,J,G,K,S.count,S.padded,logTwo H.fit S.count,logTwo H.fit S.padded,
      S.seed,S.pairs,S.precision,C⟩

include H S J G K in
theorem machine_serves {Y : Type} {s : Y → ℕ} {v : Y → Word}
    (a : Y → X) (q : Y → Point) (U : Access r u s v a)
    (Q : Computes s v (fun y => point (q y)))
    (short : ∀ y, (point (q y)).length ≤ L (a y)) :
    Serves s v (fun y => machine F₀ B (a y) (q y))
      (fun y => (D (a y)).time) (fun _ => record) := by
  have R := F₀.frame.base
  exact dispatch_serves (L := L) (p := sender A n) (j := l) (g := g) (k := k)
    (T := attempts D) (m := padded D) (e := count (digitsOf D)) (s := seeds d n b)
    (n := n) (b := b) (t := fun x => durationOf (digitsOf D x)) (fuel := repairTime D)
    (sites := fun x => sitesAt I f (n x)) (layout F₀ B) (fun x => (D x).pick) F₀.frame
    (installed_inputs F₀ H S B J G K)
    (criterion (X := Query L) (b := fun y => b y.x) (n := fun y => n y.x)
      (m := fun y => pivots (n y.x) (d (n y.x)))
      (fun y => (D y.x).tape) (fun y => (D y.x).target) (R.get S.output)
      (R.get H.tape) (R.get H.target))
    H.pick a q U Q short

include H S in
theorem duration : Num r u (fun x => (D x).time) :=
  tick_code H.fit S.count (plus H.fit
    (times H.fit (number H.fit 12) (plus H.fit S.pairs (number H.fit 1)))
    (number H.fit 7)) S.precision

end
end OwfCommit.OpeningDevice
