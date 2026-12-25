import V19GaugeProofReplay

/-! Uniform classical control for one trial and all repair attempts. -/
namespace OwfCommit.V19GaugeProof

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofJoin V19RoutineProofMul
open V19RoutineProofFlush V19RoutineProofRelease V19RoutineProofChoose
open V19RoutineProofPredicate (branch)
open V19RoutineProofSum (numEq)
open V19FlowProofPlan (Plan)
open V19ResponderProofData (Serves Access Slots)
open V19ResponderProofLocal (bind constant)
open V19ResponderProofCompose (thenDo transform fixed)
open V19ResponderProofLoop (loop atTick Iterate)
open V19DecodeProofLoad (gatesOf)
open V19DecodeProofList (Commands)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false


variable {X : Type} {r d k n t m : X → ℕ} {u : X → Word} {Z Y : X → Type}
    {C : ∀ x, Components (Z x) (d x) (k x)} {enc : ∀ x, Z x → Word}
    {out : ∀ x, Y x → Word}

theorem seq_serves {P : ∀ x, Run (Z x) (d x) (k x) (t x)}
    (Q : ∀ x, Z x → Run (Y x) (d x) (k x) (m x))
    (A : Serves r u (fun x => (P x).plan) t enc)
    (width : Computes r u (digits k)) (clock : Computes r u (digits t))
    (B : ∀ {T : Type} {s : T → ℕ} {v : T → Word} (a : T → X) (z : ∀ y, Z (a y)),
      Access r u s v a → Computes s v (fun y => enc (a y) (z y)) →
      Serves s v (fun y => (Q (a y) (z y)).plan) (fun y => m (a y)) (fun y => out (a y))) :
    Serves r u (fun x => (seq (P x) (Q x)).plan) (fun x => t x + m x) out :=
  thenDo (m := m) (fun x z => (Q x z).plan) A width clock (fun a _ H _ _ val => B a _ H val)


theorem packed_serves {j l : X → ℕ} {F : ∀ x, Run Unit (d x) (k x) (j x)}
    {B : ∀ x, Run Unit (d x) (k x) (l x)} {M : ∀ x, Run (Z x) (d x) (k x) (t x)}
    (width : Computes r u (digits k)) (start : Computes r u (digits j))
    (clock : Computes r u (digits t))
    (A : Serves r u (fun x => (F x).plan) j unitCode)
    (T : Serves r u (fun x => (M x).plan) t enc)
    (U : Serves r u (fun x => (B x).plan) l unitCode) :
    Serves r u (fun x => (packed (F x) (M x) (B x)).plan)
      (fun x => j x + (t x + l x)) enc := by
  apply seq_serves (fun x _ => seq (M x) fun z => changeLabel (B x) fun _ => z)
    A width start
  intro T' s v a _ H _
  apply seq_serves (fun i z => changeLabel (B (a i)) fun _ => z)
    (T.pull H) (H.get width) (H.get clock)
  intro T'' s' v' j z G val
  exact transform (fun i _ => z i) (U.pull (H.trans G)) (fun _ _ L _ => L.get val)

theorem clean_time (fit : Fits r u) (count : Computes r u (digits n)) :
    Computes r u (digits fun x => cleanupTicks 3 (n x)) :=
  numEq (times fit (times fit (number fit 2) count) (number fit 3))
    (fun _ => (cleanupTicks_eq _ _).symm)

theorem repair_time (fit : Fits r u) (count : Computes r u (digits n)) :
    Computes r u (digits fun x => repairTicks 3 1 1 (n x)) :=
  plus fit (number fit 0) (plus fit (plus fit (plus fit (number fit 3)
    (clean_time fit count)) (number fit 1)) (number fit 1))

theorem cycle_time (fit : Fits r u) (count : Computes r u (digits n)) :
    Computes r u (digits fun x => duration (n x)) :=
  plus fit (number fit 3) (plus fit (repair_time fit count) (number fit 1))

theorem heal_serves {P Q : ∀ x, Run Bool (d x) (k x) 3}
    {F B : ∀ x, Run Unit (d x) (k x) 1}
    (fit : Fits r u) (width : Computes r u (digits k)) (count : Computes r u (digits n))
    (A : Serves r u (fun x => (P x).plan) (fun _ => 3) bitCode)
    (T : Serves r u (fun x => (Q x).plan) (fun _ => 3) bitCode)
    (U : Serves r u (fun x => (F x).plan) (fun _ => 1) unitCode)
    (V : Serves r u (fun x => (B x).plan) (fun _ => 1) unitCode) :
    Serves r u (fun x => (heal (P x) (Q x) (F x) (B x) (n x)).plan)
      (fun x => repairTicks 3 1 1 (n x)) unitCode := by
  have time := plus fit (number fit 3) (clean_time fit count)
  have restored : Serves r u (fun x => (restore (P x) (Q x) (n x)).plan)
      (fun x => 3 + cleanupTicks 3 (n x)) unitCode := by
    apply seq_serves (fun x => clear (Q x) (P x) (n x)) A width (number fit 3)
    intro Y s v a b H bit
    exact clear_serves H.fit (H.get width) (T.pull H) (A.pull H) (H.get count) bit
  have empty : Serves r u (fun x => (idle (D := d x) (k := k x) (t := 0) ()).plan)
      (fun _ => 0) unitCode :=
    fixed (v := fun _ => ()) (literal fit [])
  exact packed_serves width (number fit 0) (plus fit time (number fit 1)) empty
    (seq_serves (fun x _ => F x) restored width time (fun _ _ H _ => U.pull H)) V

structure Programs (r : X → ℕ) (u : X → Word)
    (C : ∀ x, Components (Z x) (d x) (k x)) (enc : ∀ x, Z x → Word) : Prop where
  trial : Serves r u (fun x => (C x).trial.plan) (fun _ => 1) unitCode
  read : Serves r u (fun x => (C x).read.plan) (fun _ => 1) enc
  estimate : Serves r u (fun x => (C x).estimate.plan) (fun _ => 1) unitCode
  test : Serves r u (fun x => (C x).test.plan) (fun _ => 1) bitCode
  before : Serves r u (fun x => (C x).before.plan) (fun _ => 1) unitCode
  observedTest : ∀ {T : Type} {s : T → ℕ} {v : T → Word} (a : T → X) (z : ∀ y, Z (a y)),
    Access r u s v a → Computes s v (fun y => enc (a y) (z y)) →
    Serves s v (fun y => ((C (a y)).observedTest (z y)).plan) (fun _ => 1) bitCode
  after : Serves r u (fun x => (C x).after.plan) (fun _ => 1) unitCode
  eraseEstimate : Serves r u (fun x => (C x).eraseEstimate.plan) (fun _ => 1) unitCode
  eraseTrial : Serves r u (fun x => (C x).eraseTrial.plan) (fun _ => 1) unitCode

theorem recorded_serves (fit : Fits r u) (width : Computes r u (digits k))
    (count : Computes r u (digits n)) (H : Programs r u C enc) :
    Serves r u (fun x => (recorded (C x) (n x)).plan)
      (fun x => duration (n x)) enc := by
  have one := number fit 1
  have read : Serves r u (fun x => (trialRead (C x)).plan) (fun _ => 3) enc :=
    packed_serves width one one H.trial H.read H.trial
  have good : Serves r u (fun x => (goodTest (C x)).plan) (fun _ => 3) bitCode :=
    packed_serves width one one H.estimate H.test H.estimate
  let R := fun x z => heal (goodTest (C x)) (observedCheck (C x) z)
    (C x).estimate (C x).eraseEstimate (n x)
  apply seq_serves (fun x z => seq (R x z) fun _ =>
    changeLabel (C x).eraseTrial fun _ => z) read width (number fit 3)
  intro T s v a z G val
  have check : Serves s v (fun i => (observedCheck (C (a i)) (z i)).plan)
      (fun _ => 3) bitCode :=
    packed_serves (G.get width) (G.get one) (G.get one) (H.before.pull G)
      (H.observedTest a z G val) (H.after.pull G)
  have restored := heal_serves G.fit (G.get width) (G.get count) (good.pull G)
    check (H.estimate.pull G) (H.eraseEstimate.pull G)
  apply seq_serves (fun i _ => changeLabel (C (a i)).eraseTrial fun _ => z i) restored
    (G.get width) (G.get (repair_time fit count))
  intro T' s' v' j _ L _
  exact transform (fun i _ => z (j i)) (H.eraseTrial.pull (G.trans L))
    (fun _ _ M _ => M.get (L.get val))

theorem source_serves (fit : Fits r u) (width : Computes r u (digits k))
    (count : Computes r u (digits n)) (H : Programs r u C enc) :
    Serves r u (fun x => (source (C x) (n x)).plan)
      (fun x => duration (n x)) bitCode where
  command := (recorded_serves fit width count H).command
  output _ _ G _ _ := literal G.fit [true]

end
end OwfCommit.V19GaugeProof
