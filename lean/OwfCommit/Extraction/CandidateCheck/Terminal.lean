import OwfCommit.Extraction.CandidateCheck.Last
import OwfCommit.Extraction.CandidateCheck.Walk

/-! Iteration between the two points of the same schedule. -/

namespace OwfCommit.CandidateCheck
open ClassicalInteraction Matrix MeasuredProgramPlan ResponseSamplerLocal
open RepairOperation
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 210000
set_option Elab.async false
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
open HeavySlotRotation HeavyHistoryWorkspace RetainedWorkspace HeavyWorkspaceSender
open SourceStopExecution SourceStopExecution.Recorder CHVSharedTerminal
open HeavyParentInstrument EffectBound
open ResponseSamplerEmbed (pull_constant pull_route)
open private OwfCommit.GroupedRepair.select from OwfCommit.Recording.GroupedRepair
open private OwfCommit.RetainedWorkspace.onSlot_mul
  OwfCommit.RetainedWorkspace.onSlot_adj from OwfCommit.Simulation.RetainedWorkspace
open private OwfCommit.RepairOperation.blank_slot from OwfCommit.Recording.RepairOperations.Shift
open private OwfCommit.RepairOperation.select_slot OwfCommit.RepairOperation.project from OwfCommit.Recording.RepairOperations.Slot

open NativeSourcePair (Final)
open CHVJointOracle (lastProgram)
open private OwfCommit.CHVJointOracle.withCycle OwfCommit.CHVJointOracle.lastAt
  OwfCommit.CHVJointOracle.lastAfter from OwfCommit.Extraction.CHV.JointOracle
open private OwfCommit.CHVSharedTerminal.firstAt OwfCommit.CHVSharedTerminal.continueFirst
  OwfCommit.CHVSharedTerminal.deadResult OwfCommit.CHVSharedTerminal.selectLast
  OwfCommit.CHVSharedTerminal.resumeToLast_seq from OwfCommit.Extraction.CHV.SharedTerminal
open private OwfCommit.CHVSourceInput.reportMap from OwfCommit.Extraction.CHV.SourceInput
open private OwfCommit.SourceInstrument.raw OwfCommit.SourceInstrument.continues
  OwfCommit.SourceInstrument.cycle from OwfCommit.Extraction.SourceInstrument
variable {X α : Type} [Fintype X] {d D k : ℕ} {J : Instrument X d} {W r : ℕ} [NeZero W]
variable {sites padded estimates seeds indices fingerprints : ℕ} {Image : Type}
  {S : Operations sites padded (localDim J) estimates seeds indices fingerprints Image}
  {I : Instrument (Option (Fin estimates)) d}
local notation "R" => (cyclic J W r S I)
local notation "N" => dim J W r
local notation "m" => localDim J
local notation "U" => (TrialDilation.forward J : Operator m)
local notation "Y" => Record indices fingerprints

local notation "Out" => Final N estimates seeds
local notation "Pair" => Option (Sum (Outcome estimates seeds indices fingerprints × Out) Out)
variable {site : Fin sites} {target : Fin indices → Bool} {witness : Fin (localDim J) → α}
  {encode : Operator D →ₗ[ℂ] Operator d} {A : Scheme α padded estimates seeds D k}
  {test : Option α → Bool}
local notation "ans" => (answer S site target witness)
local notation "simple" => (check J W r S site target witness test)
local notation "both" => (fun o : Pair => simple (o.bind fun x => x.elim Prod.snd id))
local notation "won" => (fun o : Option α => if test o then (1 : Operator D) else 0)

variable [Nonempty (Fin seeds)]
local notation "last₀" => OwfCommit.CHVJointOracle.lastAt R
local notation "raw₀" => OwfCommit.SourceInstrument.raw
local notation "run₀" => OwfCommit.SourceInstrument.continues



theorem last_dead (ht : test none = false)
    {T : ℕ} (tape : Fin T → Fin padded) (j : Fin T) :
    pull (last₀ false T tape j) simple = 0 := by
  induction T with
  | zero => exact j.elim0
  | succ T ih =>
    rw [OwfCommit.CHVJointOracle.lastAt]
    cases j using Fin.cases with
    | zero =>
      simp [lastProgram,pull_constant,check,ht]
    | succ j =>
      rw [Fin.cases_succ,OwfCommit.CHVJointOracle.withCycle,pull_continueWith,ofInstrument,
        OwfCommit.SourceInstrument.cycle,ite_eq_right (by decide),ipull_pure]
      exact ih _ _

theorem Verified.suffix (H : Verified J S I site target witness encode A)
    (ht : test none = false)
    {T : ℕ} (tape : Fin T → Fin padded) (j : Fin T)
    (v : ℕ → Fin padded) (same : ∀ i : Fin T, v i.val = tape i)
    {used : ℕ} (fits : used+T ≤ W) :
    Restricts J W r used (pull (last₀ true T tape j) simple)
      (encode (eval (A.suffix v j.val) (j.val*A.steps.cost + A.endTime) [] won)) := by
  induction T generalizing v used with
  | zero => exact j.elim0
  | succ T ih =>
    rw [OwfCommit.CHVJointOracle.lastAt,Scheme.suffix]
    cases j using Fin.cases with
    | zero =>
      rw [Fin.cases_zero,Fin.val_zero,Scheme.eval_start]
      exact H.last_read (by omega) ht

    | succ j =>
      rw [Fin.cases_succ,Fin.val_succ,Scheme.eval_travel,show v 0 = tape 0 from same 0,
        OwfCommit.CHVJointOracle.withCycle,pull_continueWith,ofInstrument]
      apply H.normal.cycle (W := W) (r := r) (used := used) (tape 0) (by omega)
      intro y
      simp only [Function.comp_apply]
      cases live : run₀ (raw₀ y) with
      | false =>
        rw [last_dead ht,ite_eq_right (by decide),ite_eq_right (by simp [ht]),map_zero]
        exact restrict_zero
      | true =>
        rw [ite_eq_left rfl]
        exact ih (Fin.tail tape) j _ (fun i => same i.succ) (by omega)


omit [Nonempty (Fin seeds)] in
theorem repaired (e : Fin estimates) (c : Fin padded) (g : Fin seeds)
    (z : Y) {used : ℕ} (fits : used < W)
    {E : Bool → Operator N} {B : Operator d}
    (next : ∀ b, Restricts J W r (used+1) (E b) (if b then B else 0)) :
    let V := OwfCommit.GroupedRepair.select ((R).read c g) z * ((R).lookahead : Operator N)
    Restricts J W r used (Vᴴ * ipull (repairRead R e c g z) E * V)
      (∑ b, ∑ j,
        let K := (S.repair e c g z).kraus b j *
          GroupedRepair.projector (TrialDilation.forward J) (S.read c g) z
        compress J (Kᴴ * (show Operator m from
          (localLayout J).extend (localLayout J) (if b then B else 0)) * K)) := by
  let V := OwfCommit.GroupedRepair.select ((R).read c g) z * ((R).lookahead : Operator N)
  change Restricts J W r used (Vᴴ * _ * V) _
  rw [repairRead,ipull_gate,ipull_reverse]
  simp only [ipull,Matrix.mul_sum,Matrix.sum_mul]
  apply restrict_sum
  intro b
  apply restrict_sum
  intro j
  let L := ((R).repair e c g z).kraus b j
  let M := (S.repair e c g z).kraus b j
  let P := GroupedRepair.projector (TrialDilation.forward J) (S.read c g) z
  have eq : L * ((R).lookahead : Operator N)ᴴ * V =
      (advanceGate J W r : Operator N) * onSlot J W r 0 (M * P) := by
    have e' : ((R).lookahead : Operator N)ᴴ * V = onSlot J W r 0 P := by
      unfold V
      rw [← Matrix.mul_assoc]
      exact OwfCommit.RepairOperation.project J W r S I c g z
    rw [Matrix.mul_assoc,e', OwfCommit.RetainedWorkspace.onSlot_mul, ← Matrix.mul_assoc]
    rfl

  have branch := (next b).slot fits (M * P)
  dsimp only at branch
  rw [← eq] at branch
  simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc] using branch

theorem first_piece (ht : test none = false) (e : Fin estimates) (c : Fin padded) (g : Fin seeds)
    (z : Y) {T : ℕ} (tape : Fin T → Fin padded) (j : Fin T)
    {used : ℕ} (fits : used < W) {B : Operator d}
    (next : ∀ b, Restricts J W r (used+1)
      (pull (last₀ b T tape j) simple) (if b then B else 0)) :
    let V := OwfCommit.GroupedRepair.select ((R).read c g) z * ((R).lookahead : Operator N)
    Restricts J W r used
      (Vᴴ * pull (finishFirst R (some target) e c tape j (g,z)) both * V)
      (piece J (S.read c g) (S.repair e c g) target ans test B z) := by
  rcases z with _ | ⟨i,l⟩
  · simp only [piece,finishFirst,pull_constant,Option.bind_none,check,ht,Bool.false_eq_true,
      ite_false,Matrix.mul_zero,Matrix.zero_mul]
    exact restrict_zero
  · by_cases hit : target i = true
    · simp only [piece,finishFirst,ite_eq_left hit,pull_report,readFirstMatch,ofInstrument]
      let V := OwfCommit.GroupedRepair.select ((R).read c g) (some (i,l)) * ((R).lookahead : Operator N)
      change Restricts J W r used (Vᴴ * ipull (Quantum.measure id)
        (fun w : Fin N => if test ((ans ∘ focus J W r) w) then 1 else 0) * V) _
      rw [diagonal_pull]
      have t : V = onSlot J W r 0 (OwfCommit.GroupedRepair.select (S.read c g) (some (i,l)) * U) := by
        rw [OwfCommit.RetainedWorkspace.onSlot_mul,OwfCommit.RepairOperation.select_slot]
        rfl
      rw [t]
      exact restrict_read test ans fits _
    · simp only [piece,finishFirst,ite_eq_right hit,OwfCommit.CHVSharedTerminal.continueFirst,
        pull_report,OwfCommit.CHVSharedTerminal.resumeToLast_seq,pull_continueWith,ofInstrument]
      exact repaired e c g (some (i,l)) fits next


theorem first_pull (e : Fin estimates) (c : Fin padded)
    {T : ℕ} (tape : Fin T → Fin padded) (j : Fin T) (E : Pair → Operator N) :
    pull (firstThen R (some target) e c tape j) E =
      ∑ g, ((PMF.uniformOfFintype (Fin seeds)) g).toReal •
        ∑ z, let V := OwfCommit.GroupedRepair.select ((R).read c g) z * ((R).lookahead : Operator N)
             Vᴴ * pull (finishFirst R (some target) e c tape j (g,z)) E * V := by
  simp only [firstThen_seq,pull_continueWith,ofInstrument,firstRead,ipull_gate,ipull_apply,
    ipull_keep,ipull_sample,ipull_measure,Matrix.sum_mul,Matrix.mul_sum,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem Verified.middle (H : Verified J S I site target witness encode A)
    (ht : test none = false) (c : Fin padded)
    {T : ℕ} (tape : Fin T → Fin padded) (j : Fin T)
    (v : ℕ → Fin padded) (same : ∀ i : Fin T, v i.val = tape i)
    {used : ℕ} (fits : used+1+T ≤ W) :
    Restricts J W r used (pull (OwfCommit.CHVSharedTerminal.firstAt R (some target) true c tape j) both)
      (encode (eval (A.middle c v j.val)
        (A.beginTime + (j.val*A.steps.cost + A.endTime)) [] won)) := by
  let B := eval (A.suffix v j.val) (j.val*A.steps.cost + A.endTime) [] won
  let t := j.val*A.steps.cost + A.endTime

  have post : (fun q : Bool × Option α =>
      eval (if q.1 then A.suffix v j.val else constant q.2) t [] won) =
      (fun q => if q.1 then B else if test q.2 then 1 else 0) := by
    funext q
    rcases q with ⟨b,x⟩
    cases b
    · exact eval_constant _ _ _ _
    · rfl
  rw [OwfCommit.CHVSharedTerminal.firstAt,ite_eq_left rfl,pull_continueWith,ofInstrument,
    Scheme.middle,eval_bind,post,Scheme.beginRead,Scheme.beginTime,eval_bind,H.normal.estimate]
  apply restrict_estimate I
  intro a
  cases a with
  | none =>
    simp only [OwfCommit.CHVSharedTerminal.deadResult,Option.elim_some,
      pull_constant,Option.bind_none,check,eval_constant,ht,Bool.false_eq_true,ite_false,map_zero]
    exact restrict_zero
  | some a =>
    simp only [first_pull,eval_bind]
    apply restrict_encoded_draw H.normal.seed
    intro g
    rw [H.first a c g test ht B]
    apply restrict_sum
    intro z
    apply first_piece ht a c g z tape j (by omega)
    intro b
    cases b
    · rw [last_dead ht,ite_eq_right (by decide)]
      exact restrict_zero
    · exact H.suffix ht tape j v same fits


theorem dead (ht : test none = false)
    {T : ℕ} (tape : Fin T → Fin padded) (i j : Fin T) :
    pull (terminalProgram R (some target) false T tape i j) both = 0 := by
  induction T with
  | zero => exact j.elim0
  | succ T ih =>
    rw [terminalProgram]
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.cases_zero,pull_constant,Option.bind_none,check,ht,Bool.false_eq_true,ite_false]
    | succ j =>
      rw [Fin.cases_succ]
      cases i using Fin.cases with
      | zero =>
        simp only [Fin.cases_zero,OwfCommit.CHVSharedTerminal.firstAt,
          OwfCommit.CHVSharedTerminal.deadResult,Option.elim_some,
          pull_constant,Option.bind_none,check,ht,Bool.false_eq_true,ite_false]
      | succ i =>
        rw [Fin.cases_succ,OwfCommit.CHVJointOracle.withCycle,pull_continueWith,ofInstrument,
          OwfCommit.SourceInstrument.cycle,ite_eq_right (by decide),ipull_pure]
        exact ih _ _ _

theorem Verified.run (H : Verified J S I site target witness encode A)
    (ht : test none = false)
    {T : ℕ} (tape : Fin T → Fin padded) (i j : Fin T) (ord : i < j)
    (v : ℕ → Fin padded) (same : ∀ i : Fin T, v i.val = tape i)
    {used : ℕ} (fits : used+T ≤ W) :
    Restricts J W r used (pull (terminalProgram R (some target) true T tape i j) both)
      (encode (eval (A.core v i.val (j.val-(i.val+1)))
        (A.coreTime i.val (j.val-(i.val+1))) [] won)) := by
  induction T generalizing v used with
  | zero => exact j.elim0
  | succ T ih =>
    rw [terminalProgram,Scheme.core,Scheme.coreTime]
    cases j using Fin.cases with
    | zero => exact False.elim (Fin.not_lt_zero i ord)
    | succ j =>
      rw [Fin.cases_succ]
      cases i using Fin.cases with
      | zero =>
        rw [Fin.cases_zero,Fin.val_zero,Fin.val_succ,Nat.succ_sub_succ_eq_sub,Nat.sub_zero,
          Scheme.eval_start,show v 0 = tape 0 from same 0]
        apply H.middle ht (tape 0) (Fin.tail tape) j _ _ (by omega)
        intro i
        rw [Nat.add_comm 1 i.val]
        exact same i.succ

      | succ i =>
        rw [Fin.cases_succ,Fin.val_succ,Fin.val_succ,Nat.succ_sub_succ_eq_sub,Scheme.eval_travel,
          show v 0 = tape 0 from same 0,OwfCommit.CHVJointOracle.withCycle,pull_continueWith,
          ofInstrument]
        apply H.normal.cycle (W := W) (r := r) (used := used) (tape 0) (by omega)
        intro y
        simp only [Function.comp_apply]
        cases live : run₀ (raw₀ y) with
        | false =>
          rw [dead ht,ite_eq_right (by decide),ite_eq_right (by simp [ht]),map_zero]
          exact restrict_zero
        | true =>
          rw [ite_eq_left rfl]
          have shift : (fun l => v (i.val+1+1+l)) = (fun l => v (i.val+1+l+1)) := by
            funext l
            congr 1
            omega
          rw [shift]
          exact ih (Fin.tail tape) i j (Nat.lt_of_succ_lt_succ ord) (fun l => v (l+1)) (fun l => same l.succ)
            (by omega)

private theorem filter_map {β γ : Type} (f : β → γ) (accept : β → Bool)
    (z : Option β) :
    Option.map f (z.filter accept) = z.bind (fun y => if accept y then some (f y) else none) := by
  cases z with
  | none => rfl
  | some y => cases eq : accept y <;> simp [Option.filter,eq]

theorem Verified.checked {T : ℕ} (H : Verified J S I site target witness encode A)
    (p : NativeIHSource.Choice T sites padded) {used : ℕ} (fits : used+T ≤ W) :
    ResponseSamplerLink.Final (fun M B => Restricts J W r used M (encode B))
      (A.plan p) (A.time T) (ResponseSamplerEmbed.route
        (checkedProgram R site target true p.schedule p.slots.1 p.slots.2)
        (Option.map fun y => witness (focus J W r y.2.2))) := by
  intro test ht
  rw [pull_route,checkedProgram,pull_report,A.eval_plan]
  have law : ((fun q : Option α => if test q then (1 : Operator N) else 0) ∘
      (Option.map fun y : Fin estimates × Fin seeds × Fin N => witness (focus J W r y.2.2))) ∘
      OwfCommit.CHVSharedTerminal.selectLast R site target =
        (fun o : Pair => check J W r S site target witness test (o.bind fun x => x.elim Prod.snd id)) := by
    funext o
    rcases o with _|q
    · rfl
    simp only [Function.comp_apply,OwfCommit.CHVSharedTerminal.selectLast,Option.bind_some,check]
    rw [filter_map]
    rfl
  rw [law]
  exact H.run ht p.schedule _ _ p.ordered (Scheme.publicTape p)
    (fun i => dite_eq_left i.isLt) fits

end
end OwfCommit.CandidateCheck
