import OwfCommit.Opening.TerminalCircuit.Steps

/-! Exact superposition of the terminal preparation columns. Each branch
retains its coin value and all fine suffix results as an immutable record. -/
namespace OwfCommit.TerminalCircuitColumns

open ClassicalInteraction Matrix SimulatorCost FiniteGateSet
open VerifierInputWalk (Steps)
open ProverInitializationScript (History)
open TerminalCircuitLocal (Test)
open TerminalCircuitArm (Coord desc desc_inj desc_length)
open TerminalCircuitPack (blank blank_position)
open TerminalCircuitView (View)
open RoundSchedulePlan (Plan pad pad_read bytes)
open CoherentSimulationShape (Setup physical)
open CoherentSimulationLayout (stage)
open CoherentSimulationStage (ComputesPlan Bounded state)
open ArgumentImplementationPad (matrix position widen Correct)
open ArgumentImplementationPrepare (direct)
open UniformWordMachine (Machine)
open MeasuredGateError (kraus)
open ProverResponseLaw (insert)
open SimulationBranchTree (traces length_outcome outcome_injective)
open CHVBranchTransport (embed)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 2400

open TerminalCircuitPlan
open TerminalCircuitRotate (placed tick tick_eq)
open TerminalCircuitSteps (prior second third)
open CoherentSimulationPad (slice)
open private OwfCommit.NPLocalResponse.insert_comp from OwfCommit.Arguments.Provers.LocalResponse

variable {p e t k a : ℕ} (A : Job p e t) (C : Covers A a k)
    (header : List Bool) (M : Machine)
    (ok : ComputesPlan (setup p a k t header) M (plan A C))

local notation "B" => setup p a k t header
local notation "β" => fun _ : Fin k => false
local notation "T" => traces A.calls
local notation "G" => second (p := p) (a := a) (k := k) (t := t) header M
local notation "H" => third (p := p) (a := a) (k := k) (t := t) header M
local notation "I" => prior (p := p) (a := a) (k := k) (t := t) header M

def stageAt (j : Fin (t+1)) : Steps (physical B M) := tick B M j.castSucc

def rest (i : ℕ) : Steps (physical B M) :=
  ((List.finRange (t+1)).drop i).flatMap (stageAt (p := p) (a := a) (k := k) header M)

local notation "tail" => rest (p := p) (a := a) (k := k) (t := t) header M

theorem rest_eq (i : ℕ) (le : i ≤ t) :
    tail i = tick B M ⟨i,by change _ < t+2; omega⟩ ++ tail (i+1) := by
  unfold rest
  rw [List.drop_eq_getElem_cons (show i < (List.finRange (t+1)).length by simpa using le)]
  simp only [List.getElem_finRange,List.flatMap_cons]
  rfl

def selected (x : Bits 2) (h : History e) :=
  arm A C x (short e t (expand k h))

def completed (x : Bits 2) (h : History e) : Matrix (Coord (physical B M)) (Coord p) ℂ :=
  insert (G x h) * (run (prep A C x (short e t (expand k h))) * matrix p a)

def prepared (x : Bits 2) (h : History e) : Matrix (Coord (p+a)) (Coord p) ℂ :=
  (selected A C x h).columns

theorem completed_eq (x : Bits 2) (h : History e) :
    completed A C header M x h = insert (G x h) * prepared A C x h := by
  rw [completed,matrix,blank_position]
  rfl

include ok in
theorem suffix (x : Bits 2) (n : ℕ) (h : History e) (len : h.length+n=t) :
    run (tail h.length) * I x h =
      ∑ y : (T n h).Path,
        completed A C header M x ((T n h).outcome y) * (T n h).product y := by
  induction n generalizing h with
  | zero =>
    have endHist : h.length = t := len
    have term : tail h.length = tick B M ⟨t,by change _ < t+2; omega⟩ := by
      rw [endHist,rest_eq _ _ _ (le_refl _)]
      rw [rest,List.drop_eq_nil_of_le (by simp : (List.finRange (t+1)).length ≤ t+1),List.flatMap_nil,List.append_nil]
    have q := recover A C h endHist []
    rw [List.append_nil] at q
    rw [term,traces]
    change _ = ∑ _ : Unit, _
    rw [Fintype.sum_unique]
    simp only [AdaptivePath.Tree.outcome,AdaptivePath.Tree.product,Matrix.mul_one]
    rw [completed,q,prior,← Matrix.mul_assoc,
      TerminalCircuitSteps.prepare A C header M ok x h endHist,Matrix.mul_assoc]

  | succ n ih =>
    have lt : h.length < t := by omega
    have next (v : Bits e) : (h ++ [v]).length+n = t := by
      rw [List.length_append,List.length_singleton]
      omega
    have resume (v : Bits e) := ih (h ++ [v]) (next v)
    simp only [List.length_append,List.length_singleton] at resume
    rw [rest_eq header M h.length lt.le,run_append,Matrix.mul_assoc,
      TerminalCircuitSteps.advance A C header M ok x h lt,traces]
    cases hw : A.calls.word h with
    | none => exact resume (fun _ => false)
    | some W =>
      let b := fun i : Fin (2^W.env) => pad e ((basis W.env).symm i)
      let D := fun i => T n (h ++ [b i])
      change _ * (∑ i : Fin (2^W.env), I x (h ++ [b i]) * slice W i) =
        ∑ _ : (i : Fin (2^W.env)) × (D i).Path, _
      rw [Fintype.sum_sigma,Matrix.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Matrix.mul_assoc,resume (b i),Matrix.sum_mul]
      apply Finset.sum_congr rfl
      intro y _
      rw [Matrix.mul_assoc]
      rfl

abbrev Path := Bits 2 × (T t []).Path

def history (z : Path A) := (T t []).outcome z.2

theorem history_len (z : Path A) : (history A z).length = t := by
  simpa only [history,List.length_nil,Nat.zero_add] using length_outcome A.calls t [] z.2

def result (z : Path A) := (T t []).product z.2

abbrev unit (z : Path A) := selected A C z.1 (history A z)

def start (z : Path A) : Coord (p+a) ↪ Coord (physical B M) := G z.1 (history A z)
def close (z : Path A) : Coord (p+a) ↪ Coord (physical B M) := H z.1 (history A z)

def amplitude (z : Path A) : Matrix (Coord (p+a)) (Coord p) ℂ :=
  (invSqrtTwo^2 : ℂ) • (prepared A C z.1 (history A z) * result A z)

def forward : Steps (physical B M) := TerminalCircuitRotate.init B M ++ tail 0

theorem room : p ≤ physical B M :=
  (Nat.le_add_right ..).trans (TerminalCircuitRotate.space B M)

theorem init :
    run (TerminalCircuitRotate.init B M) * insert (blank (room (p := p) (a := a) (k := k) (t := t) header M)) =
      ∑ x : Bits 2, (invSqrtTwo^2 : ℂ) • I x ([] : History e) := by
  rw [show blank (room (p := p) (a := a) (k := k) (t := t) header M) =
      (position p a).trans (blank (TerminalCircuitRotate.space B M)) from by
        rw [blank_position,TerminalCircuitPack.blank_trans],
    ← OwfCommit.NPLocalResponse.insert_comp,← Matrix.mul_assoc,TerminalCircuitRotate.start_eq,
    Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Matrix.smul_mul]
  rfl

include ok in
theorem columns :
    run (forward (p := p) (a := a) (k := k) (t := t) header M) *
        insert (blank (room (p := p) (a := a) (k := k) (t := t) header M)) =
      ∑ z : Path A, insert (start (a := a) (k := k) A header M z) * amplitude A C z := by
  rw [forward,run_append,Matrix.mul_assoc,init (e := e) header M,Matrix.mul_sum,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  have go := suffix A C header M ok x t [] (by simp)
  rw [List.length_nil] at go
  rw [Matrix.mul_smul,go,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [completed_eq,Matrix.mul_assoc,← Matrix.mul_smul]
  rfl

end
end OwfCommit.TerminalCircuitColumns
