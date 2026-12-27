import OwfCommit.Opening.TerminalCircuit.Rotate
import OwfCommit.Opening.TerminalCircuit.Plan

/-! One controller step on a compact history gives exactly the original
Kraus matrix. This applies before the opening check, after the check,
and at every earlier measured call. -/
namespace OwfCommit.TerminalCircuitSteps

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
open CoherentSimulationPad (slice)
open private OwfCommit.NPLocalResponse.insert_comp from OwfCommit.Arguments.Provers.LocalResponse

section Generic
variable (B : Setup) (M : Machine) (P : Bits B.c → Plan (2^B.p) B.k)
    (ok : ComputesPlan B M P) (valid : Bounded B P)
    (x : Bits B.c) (h : History B.k) (j : Fin B.t) (eq : h.length = j.val)

include ok valid eq in
theorem rotated :
    run (tick B M j) * insert (placed B M x h) =
      match (P x).word h with
      | none => insert (placed B M x (h ++ [fun _ : Fin B.k => false]))
      | some W => ∑ i : Fin (2^W.env),
          insert (placed B M x (h ++ [pad B.k ((basis W.env).symm i)])) * slice W i := by
  let lt := eq.trans_lt j.isLt
  rw [show j = ⟨h.length,lt⟩ from Fin.ext eq.symm,placed,
    ← OwfCommit.NPLocalResponse.insert_comp,← Matrix.mul_assoc,tick_eq,Matrix.mul_assoc,
    CoherentSimulationStage.one B M rfl P x h lt ok valid]
  cases (P x).word h with
  | none => exact OwfCommit.NPLocalResponse.insert_comp _ _
  | some W =>
    simp only [Matrix.mul_sum,← Matrix.mul_assoc,OwfCommit.NPLocalResponse.insert_comp,placed]

include ok valid eq in
theorem single (w : Steps B.p) (hW : (P x).word h = some (direct w).word) :
    run (tick B M j) * insert (placed B M x h) =
      insert (placed B M x (h ++ [fun _ => false])) * run w := by
  rw [rotated B M P ok valid x h j eq,hW]
  change ∑ i : Fin 1, insert (placed B M x (h ++ [pad B.k ((basis 0).symm i)])) *
      kraus (2^B.p) 1 (direct w).word.columns i = _
  rw [Fintype.sum_unique,ArgumentImplementationPrepare.single]
  have zero (v : Bits 0) : pad B.k v = fun _ => false := by funext i; simp [pad]
  rw [zero]

end Generic

variable {p e t k a : ℕ} (A : Job p e t) (C : Covers A a k)
    (header : List Bool) (M : Machine)
    (ok : ComputesPlan (setup p a k t header) M (plan A C))

local notation "B" => setup p a k t header
local notation "β" => fun _ : Fin k => false
local notation "T" => traces A.calls

def first (x : Bits 2) (h : History e) := placed B M x (expand k h)
def second (x : Bits 2) (h : History e) := placed B M x (expand k h ++ [β])
def third (x : Bits 2) (h : History e) := placed B M x (expand k h ++ [β] ++ [β])

local notation "F" => first (p := p) (a := a) (k := k) (t := t) header M
local notation "G" => second (p := p) (a := a) (k := k) (t := t) header M
local notation "H" => third (p := p) (a := a) (k := k) (t := t) header M

def prior (x : Bits 2) (h : History e) : Matrix (Coord (physical B M)) (Coord p) ℂ :=
  insert (F x h) * matrix p a

include ok in
theorem advance (x : Bits 2) (h : History e) (lt : h.length < t) :
    run (tick B M ⟨h.length,by change _ < t+2; omega⟩) *
        prior (e := e) (p := p) (a := a) (k := k) (t := t) header M x h =
      match A.calls.word h with
      | none => prior (e := e) (p := p) (a := a) (k := k) (t := t) header M x (h ++ [fun _ : Fin e => false])
      | some W => ∑ i : Fin (2^W.env),
          prior (e := e) (p := p) (a := a) (k := k) (t := t) header M x
            (h ++ [pad e ((basis W.env).symm i)]) * slice W i := by
  unfold prior first
  rw [← Matrix.mul_assoc,rotated B M (plan A C) ok (bounded A C header) x (expand k h) _
    (length_expand k h),before A C x h lt]
  cases eq : A.calls.word h with
  | none => rw [expand_none]; rfl
  | some W =>
    obtain ⟨blank,fit,_⟩ := C.valid h W eq
    change (∑ i : Fin (2^W.env),
      ProverResponseLaw.insert (placed B M x (expand k h ++ [pad k ((basis W.env).symm i)])) *
        slice (widen W a) i) * matrix p a = _
    rw [Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [expand_some h fit C.size,Matrix.mul_assoc,Matrix.mul_assoc,
      ArgumentImplementationPad.intertwines W a blank]

include ok in
theorem prepare (x : Bits 2) (h : History e) (eq : h.length = t) :
    run (tick B M ⟨t,by change _ < t+2; omega⟩) * insert (F x h) =
      insert (G x h) * run (prep A C x ⟨h,eq.le⟩) :=
  single B M (plan A C) ok (bounded A C header) x (expand k h) _ ((length_expand k h).trans eq)
    _ (last A C x h eq)

include ok in
theorem finish (x : Bits 2) (h : History e) (eq : h.length = t) :
    run (tick B M ⟨t+1,by change _ < t+2; omega⟩) * insert (G x h) =
      insert (H x h) * run (read A C x ⟨h,eq.le⟩) :=
  single B M (plan A C) ok (bounded A C header) x (expand k h ++ [β]) _
    (by simp only [List.length_append,length_expand,List.length_singleton,eq]) _ (final A C x h eq)

end
end OwfCommit.TerminalCircuitSteps
