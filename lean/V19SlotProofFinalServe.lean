import V19SlotProofFinalSelect
import V19SlotProofFinalScheme

/-! Generation of the two local controller fields from the same
components that generate the ordinary repair, a terminal readout,
and the public target test on the coarse label. -/
namespace OwfCommit.V19SlotProofFinalServe

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofJoin V19RoutineProofMul
open V19RoutineProofFlush V19RoutineProofRelease V19RoutineProofChoose
open V19CircuitProofPacket (cat)
open V19FlowProofPlan (Plan)
open V19ResponderProofData (Serves Access Slots)
open V19ResponderProofCompose (transform fixed)
open V19FlowProofSpec (record)
open V19GaugeProof
open SourceStopExecution.Recorder (Record)
open V19SlotProofFinalFirst (hit miss branch duration first)
open V19SlotProofFinalRead (last full)
open V19SlotProofFinalSelect (encoded emptyCode noneCode)
open V19SlotProofFinalScheme (healRun finalRun beginRun)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r d q k n t w i g : X → ℕ} {u : X → Word}

theorem hit_serves (fit : Fits r u) (K : Computes r u (digits k))
    {P : ∀ x, Run (Option (Bits (w x))) (d x) (k x) 1}
    (A : Serves r u (fun x => (P x).plan) (fun _ => 1) (fun _ => record)) :
    Serves r u (fun x => (hit (P x) (t x)).plan) (fun x => 1+(t x+1)) (fun _ => encoded) := by
  apply seq_serves (m := fun x => t x+1) (fun x y => idle (false,y)) A K (number fit 1)
  intro Y s v p y H val
  exact fixed (v := fun a => (false,y a)) (cat H.fit (literal H.fit [false]) val)

theorem miss_serves (fit : Fits r u) (K : Computes r u (digits k))
    (W : Computes r u (digits w)) (T : Computes r u (digits t))
    {F L : ∀ x, Run Unit (d x) (k x) 1}
    {R : ∀ x, Run Bool (d x) (k x) (t x)}
    (A : Serves r u (fun x => (F x).plan) (fun _ => 1) unitCode)
    (B : Serves r u (fun x => (R x).plan) t bitCode)
    (C : Serves r u (fun x => (L x).plan) (fun _ => 1) unitCode) :
    Serves r u (fun x => (miss (α := Bits (w x)) (F x) (R x) (L x)).plan)
      (fun x => 1+(t x+1)) (fun _ => encoded) := by
  apply seq_serves (fun x _ => V19GaugeProof.seq (R x) fun b =>
    changeLabel (L x) fun _ => ((b,none) : Bool × Option (Bits (w x)))) A K (number fit 1)
  intro Y s v p _ H _
  apply seq_serves (fun x b => changeLabel (L (p x)) fun _ =>
    ((b,none) : Bool × Option (Bits (w (p x))))) (B.pull H) (H.get K) (H.get T)
  intro Z a l j z G val
  have absent := noneCode G.fit (G.get (H.get W))
  exact transform (fun x _ => ((z x,none) : Bool × Option (Bits (w (p (j x))))))
    (C.pull (H.trans G)) (fun _ _ M _ => M.get (cat G.fit val absent))

variable {Z : X → Type} {C : ∀ x, Components (Z x) (d x) (k x)}
    {enc : ∀ x, Z x → Word}

theorem fix_serves (fit : Fits r u) (K : Computes r u (digits k))
    (N : Computes r u (digits n)) (H : Programs r u C enc)
    {Y : Type} {s : Y → ℕ} {v : Y → Word} (p : Y → X) (z : ∀ y, Z (p y))
    (G : Access r u s v p) (val : Computes s v (fun y => enc (p y) (z y))) :
    Serves s v (fun y => (healLive (goodTest (C (p y))) (observedCheck (C (p y)) (z y))
      (C (p y)).estimate (C (p y)).eraseEstimate (n (p y))).plan)
      (fun y => repairTicks 3 1 1 (n (p y))) bitCode := by
  have one := number fit 1
  have good : Serves r u (fun x => (goodTest (C x)).plan) (fun _ => 3) bitCode :=
    packed_serves K one one H.estimate H.test H.estimate
  have check : Serves s v (fun y => (observedCheck (C (p y)) (z y)).plan)
      (fun _ => 3) bitCode :=
    packed_serves (G.get K) (G.get one) (G.get one) (H.before.pull G)
      (H.observedTest p z G val) (H.after.pull G)
  have restored := heal_serves G.fit (G.get K) (G.get N) (good.pull G)
    check (H.estimate.pull G) (H.eraseEstimate.pull G)
  exact transform (fun _ _ => true) restored (fun _ _ M _ => literal M.fit [true])

variable {plans : ∀ x, Components (Record (i x) (g x)) (2^(q x)) (k x)}
    {label : ∀ x, Record (i x) (g x) → Word}
    {a : ∀ x, Fin (d x) ↪ Fin (2^(q x))}
    {out : ∀ x, Fin (d x) → Option (Bits (w x))}
    {time : ∀ x, q x ≤ k x}
    {target : ∀ x, Fin (i x) → Bool}

/-- The classical branch selector consumes only the coarse label.
The full measurement is called only on the matching branch. -/
def Testable (r : X → ℕ) (u : X → Word)
    (label : ∀ x, Record (i x) (g x) → Word) (target : ∀ x, Fin (i x) → Bool) : Prop :=
  ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (p : Y → X)
    (z : ∀ y, Record (i (p y)) (g (p y))), Access r u s v p →
      Computes s v (fun y => label (p y) (z y)) →
      Computes s v (fun y => [(z y).isSome]) ∧
      Computes s v (fun y => [(z y).any fun b => target (p y) b.1])

theorem final_serves (fit : Fits r u) (K : Computes r u (digits k))
    (H : Programs r u plans label)
    (A : Serves r u (fun x => (full (a x) (out x) (time x)).plan)
      (fun _ => 1) (fun _ => record)) :
    Serves r u (fun x => (finalRun (a x) (out x) (plans x) (time x)).plan)
      (fun _ => 2) (fun _ => record) :=
  seq_serves (fun x _ => full (a x) (out x) (time x)) H.trial K (number fit 1)
    (fun _ _ G _ => A.pull G)

theorem begin_serves (fit : Fits r u) (K : Computes r u (digits k))
    (W : Computes r u (digits w)) (N : Computes r u (digits n))
    (H : Programs r u plans label) (control : Testable r u label target)
    (A : Serves r u (fun x => (full (a x) (out x) (time x)).plan)
      (fun _ => 1) (fun _ => record)) :
    Serves r u (fun x => (beginRun (a x) (out x) (plans x) (target x) (n x) (time x)).plan)
      (fun x => V19SlotProofFinalFirst.duration (repairTicks 3 1 1 (n x))) (fun _ => encoded) := by
  let post := fun x => branch (plans x).trial (full (a x) (out x) (time x))
    (healRun (plans x) (n x)) (plans x).eraseTrial (target x)
  have seen : Serves r u (fun x => (V19GaugeProof.seq (plans x).read (post x)).plan)
      (fun x => 1+(1+(repairTicks 3 1 1 (n x)+1))) (fun _ => encoded) := by
    apply seq_serves post H.read K (number fit 1)
    intro Y s v p z G val
    obtain ⟨present,matched⟩ := control p z G val
    have success := hit_serves (t := fun y => repairTicks 3 1 1 (n (p y)))
      G.fit (G.get K) (A.pull G)
    have fallback := miss_serves G.fit (G.get K) (G.get W) (G.get (repair_time fit N))
      (H.trial.pull G) (fix_serves fit K N H p z G val) (H.eraseTrial.pull G)
    have absent : Serves s v (fun y => (idle (D := 2^(q (p y))) (k := k (p y))
        (t := 1+(repairTicks 3 1 1 (n (p y))+1)) ((false,none) : Bool × Option (Bits (w (p y))))).plan)
        (fun y => 1+(repairTicks 3 1 1 (n (p y))+1)) (fun _ => encoded) :=
      fixed (v := fun _ => (false,none)) (emptyCode G.fit (G.get W) false)
    have sel := V19SlotProofFinalSelect.choose present
      (V19SlotProofFinalSelect.choose matched success fallback) absent
    refine V19ResponderProofOption.replace sel ?_ (fun _ => rfl)
    intro y
    cases hz : z y with
    | none => rfl
    | some pair =>
      cases ht : target (p y) pair.1 <;> simp [post,branch,ht,healRun]
  exact seq_serves (fun x _ => V19GaugeProof.seq (plans x).read (post x))
    H.trial K (number fit 1) (fun _ _ G _ => seen.pull G)

end
end OwfCommit.V19SlotProofFinalServe
