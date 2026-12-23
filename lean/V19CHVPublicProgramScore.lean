import V19CHVPublicSchedule
import V19CHVScheduleComparison

/-! Linear acceptance scores of the scheduled public CHV Program. -/
namespace OwfCommit.V19CHVPublicProgramScore

open Matrix ClassicalInteraction V19HeavyParentInstrument V19CHVGlobalPadding
open V19CHVScheduleComparison InteractiveHashing
open scoped Classical ENNReal ComplexOrder MatrixOrder
noncomputable section

attribute [local instance] nodeFintype
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open private OwfCommit.V19CHVSourceInput.reportMap from V19CHVSourceInput
open private OwfCommit.V19CHVIdealStrategy.prepend OwfCommit.V19CHVIdealStrategy.nextAfterRecord
  OwfCommit.V19CHVIdealStrategy.rewindReport from V19CHVIdealStrategy
open private OwfCommit.V19CHVScheduleComparison.score_zero from V19CHVScheduleComparison
open private OwfCommit.V19CHVPaddedRead.represent OwfCommit.V19CHVPaddedRead.represent_mul
  OwfCommit.V19CHVPaddedRead.represent_star OwfCommit.V19CHVPaddedRead.coords from V19CHVPaddedRead
open private OwfCommit.V19CHVBranchTransport.fromFinite from V19CHVBranchTransport

variable {d : ℕ} {Q : Type} (P : (pos w : ℕ) → Q → Bits w → Program (Option (Bool × Q)) d)
  {r k p : ℕ} {q : Q}

local notation "G" => Global P r k p q
local notation "M" => V19CHVPublicSchedule.BankOperator P (r := r) (k := k) (p := p) (q := q)
local notation "D" => Fintype.card (Global P r k p q)
local notation "J" => JointOperator D 1
local notation "axes" => OwfCommit.V19CHVPaddedRead.coords P (r := r) (k := k) (p := p) (q := q)
local notation "repr" => OwfCommit.V19CHVPaddedRead.represent P (r := r) (k := k) (p := p) (q := q)
local notation "unflat" => OwfCommit.V19CHVBranchTransport.fromFinite P (m := r) (k := k) (p := p) (q := q)
local notation "rows" => V19CHVPublicInstrument.publicRows P (r := r) (k := k) (p := p) (q := q)

def appendReply {w : ℕ} (p : ℕ) (H : Transcript) (h : Bits w) (b : Bool) : Transcript :=
  H ++ [([b], InteractiveHashing.encodeRow (p + H.length) h)]

/-- Rewind and Record-then-Rewind of the actual public oracle. Their live
reports carry the completed chronological history. -/
def node (noise : ℝ) (positive : 0 < noise) (upper : noise ≤ 1/2) (pos w : ℕ)
    (H : Transcript) : V19CHVIdealStrategy.Node Transcript D pos w H where
  rewind y := OwfCommit.V19CHVSourceInput.reportMap (V19CHVIdealStrategy.rewind (rows H) noise positive upper y)
    (Option.map fun (h,b,_) => (h,b,appendReply p H h b))
  recordThenRewind := OwfCommit.V19CHVSourceInput.reportMap
    (V19CHVIdealStrategy.recordThenRewind (fun h : Bits w => rows H h) noise positive upper)
    (Option.map fun (h,b,_,z) => (h,b,appendReply p H h b,z))

/-- Put the bank operator in the Program's finite coordinates with a
one-dimensional reference. -/
def input (ρ : M) : J := SourceRootReadout.unitReference (repr ρ)

local notation "input₀" => input P (r := r) (k := k) (p := p) (q := q)

private theorem repr_unflat (K : Operator D) : repr (unflat K) = K := by
  ext i j : 1
  change K ((axes).symm (axes i)) ((axes).symm (axes j)) = K i j
  simp only [Equiv.symm_apply_apply]

private theorem unflat_repr (K : M) : unflat (repr K) = K := by
  ext i j : 1
  change K (axes ((axes).symm i)) (axes ((axes).symm j)) = K i j
  simp only [Equiv.apply_symm_apply]

private theorem branch_rank_one {X : Type} [Fintype X] (I : Instrument X D) (x : X)
    (hRank : I.rank x = 1) (K ρ : M)
    (hK : ∀ i : Fin (I.rank x), I.kraus x i = repr K) :
    I.branch x (input₀ ρ) = input₀ (K * ρ * Kᴴ) := by
  rw [input, SourceRootReadout.unitReference_branch, input]
  congr 1
  unfold SourceRootReadout.branchOperator
  simp only [hK, OwfCommit.V19CHVPaddedRead.represent_mul, OwfCommit.V19CHVPaddedRead.represent_star]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hRank, one_nsmul]

private theorem branch_zero {X : Type} [Fintype X] (I : Instrument X D) (x : X)
    (zero : ∀ i, I.kraus x i = 0) (ρ : J) : I.branch x ρ = 0 := by
  simp only [Instrument.branch, zero, map_zero, Matrix.zero_mul, Finset.sum_const_zero]

/-- An arbitrary terminal effect indexed by completed public history.
Failed reports contribute zero to acceptance. -/
def terminalTest {n : ℕ}
    (T : Transcript → V19CHVPublicSchedule.BankOperator P (r := r) (k := k) (p := p) (q := q)) :
    Test (Option (PublicTranscript n k × Transcript)) D 1
  | none => 0
  | some (_,H) =>
    { toFun := fun σ => (T H * unflat (SourceRootReadout.reduced σ)).trace
      map_add' := fun σ τ => by
        have mapAdd : unflat (SourceRootReadout.reduced (σ + τ)) =
            unflat (SourceRootReadout.reduced σ) + unflat (SourceRootReadout.reduced τ) := by
          ext i j : 1
          simp [OwfCommit.V19CHVBranchTransport.fromFinite, SourceRootReadout.reduced, Matrix.add_apply]
        rw [mapAdd, Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c σ => by
        have mapSmul : unflat (SourceRootReadout.reduced (c • σ)) =
            c • unflat (SourceRootReadout.reduced σ) := by
          ext i j : 1
          simp [OwfCommit.V19CHVBranchTransport.fromFinite, SourceRootReadout.reduced, Matrix.smul_apply]
        rw [mapSmul, Matrix.mul_smul, Matrix.trace_smul]
        rfl }

variable (η : ℝ) (hp : 0 < η) (hu : η ≤ 1/2)
variable (T : Transcript → V19CHVPublicSchedule.BankOperator P (r := r) (k := k) (p := p) (q := q))

local notation "N" => node P (r := r) (k := k) (p := p) (q := q) η hp hu
local notation "f" => terminalTest P (r := r) (k := k) (p := p) (q := q) T
local notation "eff" => V19CHVPublicSchedule.effect P (r := r) (k := k) (p := p) (q := q) η hp hu T
local notation "rewK" => V19CHVPublicSchedule.rewindKraus P (r := r) (k := k) (p := p) (q := q) η
local notation "recK" => V19CHVPublicFineRead.recordKraus P (r := r) (k := k) (p := p) (q := q)
local notation "adv" => V19CHVPublicSchedule.advance p

@[simp] theorem terminalTest_live {n : ℕ} (t : PublicTranscript n k) (H : Transcript) (ρ : M) :
    f (some (t,H)) (input₀ ρ) = (T H * ρ).trace := by
  change (T H * unflat (SourceRootReadout.reduced (SourceRootReadout.unitReference (repr ρ)))).trace = _
  have reduce (A : Operator D) : SourceRootReadout.reduced (SourceRootReadout.unitReference A) = A := by
    ext i j : 1
    simp [SourceRootReadout.reduced, SourceRootReadout.unitReference]
  rw [reduce,unflat_repr]

private theorem terminalTest_prepend {n : ℕ} (h : Bits (k+n)) (b : Bool) :
    terminalTest P (r := r) (k := k) (p := p) (q := q) (n := n+1) T ∘
      Option.map (fun (out : PublicTranscript n k × Transcript) => (((h,b),out.1),out.2)) =
      (f : Test (Option (PublicTranscript n k × Transcript)) D 1) := by
  funext s
  cases s <;> rfl

section FineSums

private theorem score_continue_fine {X Y : Type} {dim ref : ℕ} (A : Program X dim)
    (next : X → Program Y dim) (test : Test Y dim ref) (ρ : JointOperator dim ref) :
    score (A.continueWith next) test ρ =
      ∑ a : A.Path, score (next (A.report a)) test (A.instrument.branch a ρ) := by
  change (∑ a : Σ a : A.Path, (next (A.report a)).Path,
      test ((A.continueWith next).report a) ((A.continueWith next).instrument.branch a ρ)) = _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  change test ((next (A.report a)).report b)
    ((V19HeavyParentInstrument.keepDependent A.instrument (fun a => (next (A.report a)).instrument)).branch ⟨a,b⟩ ρ) = _
  rw [V19HeavyParentInstrument.keepDependent_branch]

include hp hu in
private theorem rewindFine {w : ℕ} (pos : ℕ) (H : Transcript) (y : Bits (w+1))
    (scoreAt : Option (Bits w × Bool × Transcript) → J → ℂ)
    (abort : ∀ σ, scoreAt none σ = 0) (zero : ∀ out, scoreAt out 0 = 0) (ρ : M) :
    let A := (N pos w H).rewind y
    (∑ a : A.Path, scoreAt (A.report a) (A.instrument.branch a (input₀ ρ))) =
      ∑ h, let K := rewK H y h false
        scoreAt (some (h,V19CHVIdealStrategy.want y h,adv H y h)) (input₀ (K * ρ * Kᴴ)) := by
  intro A
  change (∑ a : Σ _ : Bits w, Bool × Bool, scoreAt (A.report a) (A.instrument.branch a (input₀ ρ))) = _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro h _
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  have reportFalse (b : Bool) : A.report ⟨h,false,b⟩ = some (h,b,appendReply p H h b) := rfl
  have reportTrue (b : Bool) : A.report ⟨h,true,b⟩ = none := rfl
  simp only [reportTrue,abort,Finset.sum_const_zero,zero_add]
  let bit := xor (V19CHVIdealStrategy.want y h) false
  have agrees : bit = V19CHVIdealStrategy.want y h := Bool.xor_false _
  rw [Finset.sum_eq_single_of_mem bit (Finset.mem_univ _)]
  · rw [reportFalse]
    have state : A.instrument.branch ⟨h,false,bit⟩ (input₀ ρ) =
        input₀ (rewK H y h false * ρ * (rewK H y h false)ᴴ) := by
      apply branch_rank_one P _ _ rfl
      intro i
      rw [Subsingleton.elim (α := Fin 1) i (0:Fin 1)]
      exact (V19CHVPublicSchedule.rewindKraus_indexed P (r := r) (k := k) (p := p) (q := q)
        η hp hu H y h false).symm
    rw [state, agrees]
    rfl
  · intro b _ different
    have empty : A.instrument.branch ⟨h,false,b⟩ (input₀ ρ) = 0 := by
      apply branch_zero P
      intro i
      exact V19CHVIdealStrategy.rewind_incompatible_zero (rows H) η hp hu y h b i
        (fun eq => different (eq.trans agrees.symm))
    rw [empty,zero]

include hp hu in
private theorem recordInput {w : ℕ} (H : Transcript) (z : Bits (w+1)) (ρ : M) :
    (V19CHVPublicInstrument.record P H η hp hu).instrument.branch (some z) (input₀ ρ) =
      let R := recK H η hp hu (some z)
      input₀ (R * ρ * Rᴴ) := by
  apply branch_rank_one P _ _ rfl
  intro i
  rw [Subsingleton.elim (α := Fin 1) i (0:Fin 1)]
  exact (repr_unflat P _).symm

include hp hu in
private theorem switchFine {w : ℕ} (pos : ℕ) (H : Transcript)
    (scoreAt : Option (Bits w × Bool × Transcript × Bits (w+1)) → J → ℂ)
    (abort : ∀ σ, scoreAt none σ = 0) (zero : ∀ out, scoreAt out 0 = 0) (ρ : M) :
    let A := (N pos w H).recordThenRewind
    (∑ a : A.Path, scoreAt (A.report a) (A.instrument.branch a (input₀ ρ))) =
      ∑ z : Bits (w+1), ∑ h, let R := recK H η hp hu (some z)
        let K := rewK H z h false
        scoreAt (some (h,V19CHVIdealStrategy.want z h,adv H z h,z))
          (input₀ (K * (R * ρ * Rᴴ) * Kᴴ)) := by
  intro A
  let next := OwfCommit.V19CHVIdealStrategy.nextAfterRecord (fun h : Bits w => rows H h) η hp hu
  change (∑ a : Σ label : Option (Bits (w+1)), (next label).Path,
    scoreAt (A.report a) (A.instrument.branch a (input₀ ρ))) = _
  rw [Fintype.sum_sigma, Fintype.sum_option]
  have failure (a : (next none).Path) : A.report ⟨none,a⟩ = none := by cases a; rfl
  simp only [failure,abort,Finset.sum_const_zero,zero_add]
  apply Finset.sum_congr rfl
  intro z _
  let B := (N pos w H).rewind z
  let addZ : Option (Bits w × Bool × Transcript) → Option (Bits w × Bool × Transcript × Bits (w+1)) :=
    Option.map fun (h,b,H') => (h,b,H',z)
  have label (a : B.Path) : A.report ⟨some z,a⟩ = addZ (B.report a) := by
    change Option.map (fun (h,b,_,z') => (h,b,appendReply p H h b,z'))
        (Option.map (fun (h,b,u) => (h,b,u,z))
          ((V19CHVIdealStrategy.rewind (rows H) η hp hu z).report a)) =
      addZ (Option.map (fun (h,b,_) => (h,b,appendReply p H h b))
        ((V19CHVIdealStrategy.rewind (rows H) η hp hu z).report a))
    rcases (V19CHVIdealStrategy.rewind (rows H) η hp hu z).report a with _ | ⟨h,b,u⟩ <;> rfl
  have state (a : B.Path) : A.instrument.branch ⟨some z,a⟩ (input₀ ρ) =
      let R := recK H η hp hu (some z)
      B.instrument.branch a (input₀ (R * ρ * Rᴴ)) := by
    rw [show A.instrument.branch ⟨some z,a⟩ (input₀ ρ) =
      B.instrument.branch a ((V19CHVPublicInstrument.record P H η hp hu).instrument.branch (some z) (input₀ ρ)) from
      V19CHVIdealStrategy.recordThenRewind_branch (rows H) η hp hu z a (input₀ ρ),
      recordInput P η hp hu]
  simp only [label,state]
  exact rewindFine P η hp hu pos H z (fun x σ => scoreAt (addZ x) σ)
    (fun σ => abort σ) (fun x => zero (addZ x)) _

end FineSums

include hp hu in
private theorem normal_score (n pos : ℕ) (H : Transcript) (y : Bits (k+n)) (ρ : M) :
    score (V19CHVIdealStrategy.normal N n k pos y H) f (input₀ ρ) =
      (eff n none H y * ρ).trace := by
  induction n generalizing pos H ρ with
  | zero =>
    simp only [V19CHVIdealStrategy.normal, score_pure, V19CHVPublicSchedule.effect_zero]
    exact terminalTest_live P T (n := 0) () H ρ
  | succ n ih =>
    let current := (N pos (k+n) H).rewind y
    let next : Option (Bits (k+n) × Bool × Transcript) → Program (Option (PublicTranscript (n+1) k × Transcript)) D
      | none => Program.pure none D
      | some (row,b,C) => OwfCommit.V19CHVIdealStrategy.prepend row b
          (V19CHVIdealStrategy.normal N n k (pos+1) (Fin.tail y) C)
    have step : V19CHVIdealStrategy.normal N (n+1) k pos y H = current.continueWith next := by
      rw [V19CHVIdealStrategy.normal]
      change current.continueWith _ = current.continueWith next
      apply congrArg (Program.continueWith current)
      funext out
      rcases out with _ | ⟨row,b,C⟩ <;> rfl
    rw [step, score_continue_fine, V19CHVPublicSchedule.effect_normal, V19CHVPublicSchedule.rewindEffect_trace]
    refine (rewindFine P η hp hu pos H y (fun out σ => score (next out) f σ)
      (fun σ => by simp only [next,score_pure,terminalTest,LinearMap.zero_apply])
      (fun out => OwfCommit.V19CHVScheduleComparison.score_zero (next out) f) ρ).trans ?_
    apply Finset.sum_congr rfl
    intro h _
    simp only [next,OwfCommit.V19CHVIdealStrategy.prepend,score_reportMap,terminalTest_prepend]
    exact ih _ _ _ _

include hp hu in
private theorem switchAt_score (n pos : ℕ) (i : Fin n) (H : Transcript) (y : Bits (k+n)) (ρ : M) :
    score (V19CHVIdealStrategy.switchAt N n k pos i y H) f (input₀ ρ) =
      (eff n (some i) H y * ρ).trace := by
  induction n generalizing pos H ρ with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · let current := (N pos (k+n) H).recordThenRewind
      let next : Option (Bits (k+n) × Bool × Transcript × Bits (k+n+1)) →
          Program (Option (PublicTranscript (n+1) k × Transcript)) D
        | none => Program.pure none D
        | some (row,b,C,z) => OwfCommit.V19CHVIdealStrategy.prepend row b
            (V19CHVIdealStrategy.normal N n k (pos+1) (Fin.tail z) C)
      have step : V19CHVIdealStrategy.switchAt N (n+1) k pos 0 y H = current.continueWith next := by
        rw [V19CHVIdealStrategy.switchAt,Fin.cases_zero]
        change current.continueWith _ = current.continueWith next
        apply congrArg (Program.continueWith current)
        funext out
        rcases out with _ | ⟨row,b,C,z⟩ <;> rfl
      rw [step,score_continue_fine,V19CHVPublicSchedule.effect_switch_now,V19CHVPublicSchedule.switchEffect_trace]
      refine (switchFine P η hp hu pos H (fun out σ => score (next out) f σ)
        (fun σ => by simp only [next,score_pure,terminalTest,LinearMap.zero_apply])
        (fun out => OwfCommit.V19CHVScheduleComparison.score_zero (next out) f) ρ).trans ?_
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro h _
      simp only [next,OwfCommit.V19CHVIdealStrategy.prepend,score_reportMap,terminalTest_prepend]
      exact normal_score P η hp hu T _ _ _ _ _
    · let current := (N pos (k+n) H).rewind y
      let next : Option (Bits (k+n) × Bool × Transcript) → Program (Option (PublicTranscript (n+1) k × Transcript)) D
        | none => Program.pure none D
        | some (row,b,C) => OwfCommit.V19CHVIdealStrategy.prepend row b
            (V19CHVIdealStrategy.switchAt N n k (pos+1) j (Fin.tail y) C)
      have step : V19CHVIdealStrategy.switchAt N (n+1) k pos j.succ y H = current.continueWith next := by
        rw [V19CHVIdealStrategy.switchAt,Fin.cases_succ]
        change current.continueWith _ = current.continueWith next
        apply congrArg (Program.continueWith current)
        funext out
        rcases out with _ | ⟨row,b,C⟩ <;> rfl
      rw [step,score_continue_fine,V19CHVPublicSchedule.effect_switch_later,V19CHVPublicSchedule.rewindEffect_trace]
      refine (rewindFine P η hp hu pos H y (fun out σ => score (next out) f σ)
        (fun σ => by simp only [next,score_pure,terminalTest,LinearMap.zero_apply])
        (fun out => OwfCommit.V19CHVScheduleComparison.score_zero (next out) f) ρ).trans ?_
      apply Finset.sum_congr rfl
      intro h _
      simp only [next,OwfCommit.V19CHVIdealStrategy.prepend,score_reportMap,terminalTest_prepend]
      exact ih _ _ _ _ _

include hp hu in
/-- Exact acceptance score of each selected CHV strategy. -/
theorem branch_score (n pos : ℕ) (s : Fin (n+1)) (H : Transcript) (y : Bits (k+n)) (ρ : M) :
    score (V19CHVIdealStrategy.branch N n k pos s y H) f (input₀ ρ) =
      (eff n (V19CHVPublicSchedule.Plan.fromChoice s) H y * ρ).trace := by
  refine Fin.cases ?_ (fun j => ?_) s
  · exact normal_score P η hp hu T n pos H y ρ
  · exact switchAt_score P η hp hu T n pos j H y ρ

include hp hu in
/-- The actual uniform public CHV Program and the backward averaged
acceptance effect give exactly the same terminal trace. -/
theorem choose_score (n pos : ℕ) (H : Transcript) (y : Bits (k+n)) (ρ : M) :
    score (V19CHVIdealStrategy.choose N n k pos y H) f (input₀ ρ) =
      (V19CHVPublicSchedule.chooseEffect P η hp hu T n H y * ρ).trace := by
  have weight : ((Fintype.card (Fin (n+1)) : ℝ≥0∞)⁻¹).toReal = (n+1 : ℝ)⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  simp only [V19CHVIdealStrategy.choose, score_draw_continueWith, branch_score,
    PMF.uniformOfFintype_apply, weight, V19CHVPublicSchedule.chooseEffect, Matrix.smul_mul,
    Matrix.trace_smul, Matrix.sum_mul, Matrix.trace_sum, Finset.smul_sum]

section ReportHistory

open V19CHVIdealStrategy

namespace HistoryProof

private def extend {w : ℕ} (pivot : ℕ) (H : Transcript) (h : Bits w) (b : Bool) : Transcript :=
  H ++ [([b], encodeRow pivot h)]

private theorem extend_pos {w : ℕ} (p : ℕ) (H : Transcript) (h : Bits w) (b : Bool) :
    p + (extend (p+H.length) H h b).length = (p+H.length)+1 := by
  simp [extend, Nat.add_assoc]

private theorem append_encode {n k : ℕ} (pos : ℕ) (H : Transcript) (h : Bits (k+n)) (b : Bool)
    (t : PublicTranscript n k) :
    extend pos H h b ++ encodeFrom (pos+1) t =
      H ++ encodeFrom pos (m := n+1) ((h,b),t) := by
  simp only [extend, encodeFrom, List.append_assoc, List.singleton_append]

private theorem unprepend {n k d : ℕ} (h : Bits (k+n)) (b : Bool)
    (later : Program (Option (PublicTranscript n k × Transcript)) d)
    (a : later.Path) (t : PublicTranscript (n+1) k) (H' : Transcript)
    (out : (OwfCommit.V19CHVIdealStrategy.prepend h b later).report a = some (t,H')) :
    ∃ tail : PublicTranscript n k, later.report a = some (tail,H') ∧ t = ((h,b),tail) := by
  change (later.report a).map (fun z => (((h,b),z.1),z.2)) = some (t,H') at out
  cases rep : later.report a with
  | none => simp [rep] at out
  | some result =>
    obtain ⟨u,C⟩ := result
    simp only [rep,Option.map_some] at out
    cases out
    exact ⟨u,rfl,rfl⟩

variable {d : ℕ} (nodes : ∀ pos w (H : Transcript), Node Transcript d pos w H)
variable (p : ℕ)
variable (rowHistory : ∀ (pos w : ℕ) (H : Transcript) (_hp : pos = p+H.length) (y : Bits (w+1)),
  ∀ a : ((nodes pos w H).rewind y).Path,
  ∀ h b next, ((nodes pos w H).rewind y).report a = some (h,b,next) →
    next = extend pos H h b)
variable (switchHistory : ∀ (pos w : ℕ) (H : Transcript) (_hp : pos = p+H.length),
  ∀ a : (nodes pos w H).recordThenRewind.Path,
  ∀ h b next z, (nodes pos w H).recordThenRewind.report a = some (h,b,next,z) →
    next = extend pos H h b)

include rowHistory in
private theorem normal_history (n k pos : ℕ) (H : Transcript) (hp : pos = p+H.length) (y : Bits (k+n))
    (a : (normal nodes n k pos y H).Path) (t : PublicTranscript n k) (H' : Transcript)
    (out : (normal nodes n k pos y H).report a = some (t,H')) :
    H' = H ++ encodeFrom pos t := by
  induction n generalizing pos H with
  | zero =>
    change some ((),H) = some (t,H') at out
    cases out
    simp [encodeFrom]
  | succ n ih =>
    let current := (nodes pos (k+n) H).rewind y
    let next : Option (Bits (k+n) × Bool × Transcript) →
        Program (Option (PublicTranscript (n+1) k × Transcript)) d
      | none => Program.pure none d
      | some (row,b,C) => OwfCommit.V19CHVIdealStrategy.prepend row b
          (normal nodes n k (pos+1) (Fin.tail y) C)
    have step : normal nodes (n+1) k pos y H = current.continueWith next := by
      rw [normal]
      change current.continueWith _ = current.continueWith next
      apply congrArg (Program.continueWith current)
      funext x
      rcases x with _ | ⟨row,b,C⟩ <;> rfl
    revert a
    rw [step]
    intro a out
    obtain ⟨path,tail⟩ := a
    change (next (current.report path)).report tail = some (t,H') at out
    generalize rep : current.report path = raw at tail out
    cases raw with
    | none => cases out
    | some result =>
      obtain ⟨h,b,C⟩ := result
      have live : C = extend pos H h b := rowHistory pos _ H hp y path h b C rep
      obtain ⟨u,repTail,rfl⟩ := unprepend h b _ tail t H' out
      have hp' : pos+1 = p+C.length := by
        rw [live,hp,extend_pos]
      rw [ih (pos+1) C hp' (Fin.tail y) tail u repTail, live, append_encode]

include rowHistory switchHistory in
private theorem switch_history (n k pos : ℕ) (i : Fin n) (H : Transcript) (hp : pos = p+H.length) (y : Bits (k+n))
    (a : (switchAt nodes n k pos i y H).Path) (t : PublicTranscript n k) (H' : Transcript)
    (out : (switchAt nodes n k pos i y H).report a = some (t,H')) :
    H' = H ++ encodeFrom pos t := by
  induction n generalizing pos H with
  | zero => exact i.elim0
  | succ n ih =>
    revert a
    refine Fin.cases ?_ (fun j => ?_) i
    · let current := (nodes pos (k+n) H).recordThenRewind
      let next : Option (Bits (k+n) × Bool × Transcript × Bits (k+n+1)) →
          Program (Option (PublicTranscript (n+1) k × Transcript)) d
        | none => Program.pure none d
        | some (row,b,C,z) => OwfCommit.V19CHVIdealStrategy.prepend row b
            (normal nodes n k (pos+1) (Fin.tail z) C)
      have step : switchAt nodes (n+1) k pos 0 y H = current.continueWith next := by
        rw [switchAt, Fin.cases_zero]
        change current.continueWith _ = current.continueWith next
        apply congrArg (Program.continueWith current)
        funext x
        rcases x with _ | ⟨row,b,C,z⟩ <;> rfl
      rw [step]
      intro a out
      obtain ⟨path,tail⟩ := a
      change (next (current.report path)).report tail = some (t,H') at out
      generalize rep : current.report path = raw at tail out
      cases raw with
      | none => cases out
      | some result =>
        obtain ⟨h,b,C,z⟩ := result
        have live : C = extend pos H h b := switchHistory pos _ H hp path h b C z rep
        obtain ⟨u,repTail,rfl⟩ := unprepend h b _ tail t H' out
        have hp' : pos+1 = p+C.length := by rw [live,hp,extend_pos]
        rw [normal_history nodes p rowHistory n k (pos+1) C hp' (Fin.tail z) tail u H' repTail,
          live, append_encode]
    · let current := (nodes pos (k+n) H).rewind y
      let next : Option (Bits (k+n) × Bool × Transcript) →
          Program (Option (PublicTranscript (n+1) k × Transcript)) d
        | none => Program.pure none d
        | some (row,b,C) => OwfCommit.V19CHVIdealStrategy.prepend row b
            (switchAt nodes n k (pos+1) j (Fin.tail y) C)
      have step : switchAt nodes (n+1) k pos j.succ y H = current.continueWith next := by
        rw [switchAt, Fin.cases_succ]
        change current.continueWith _ = current.continueWith next
        apply congrArg (Program.continueWith current)
        funext x
        rcases x with _ | ⟨row,b,C⟩ <;> rfl
      rw [step]
      intro a out
      obtain ⟨path,tail⟩ := a
      change (next (current.report path)).report tail = some (t,H') at out
      generalize rep : current.report path = raw at tail out
      cases raw with
      | none => cases out
      | some result =>
        obtain ⟨h,b,C⟩ := result
        have live : C = extend pos H h b := rowHistory pos _ H hp y path h b C rep
        obtain ⟨u,repTail,rfl⟩ := unprepend h b _ tail t H' out
        have hp' : pos+1 = p+C.length := by rw [live,hp,extend_pos]
        rw [ih (pos+1) j C hp' (Fin.tail y) tail u repTail, live, append_encode]

include rowHistory switchHistory in
private theorem branch_history (n k pos : ℕ) (s : Fin (n+1)) (H : Transcript) (hp : pos = p+H.length)
    (y : Bits (k+n)) (a : (branch nodes n k pos s y H).Path) (t : PublicTranscript n k) (H' : Transcript)
    (out : (branch nodes n k pos s y H).report a = some (t,H')) :
    H' = H ++ encodeFrom pos t := by
  revert a
  refine Fin.cases ?_ (fun j => ?_) s
  · rw [V19CHVIdealStrategy.branch_zero]
    intro a out
    exact normal_history nodes p rowHistory n k pos H hp y a t H' out
  · rw [V19CHVIdealStrategy.branch_succ]
    intro a out
    exact switch_history nodes p rowHistory switchHistory n k pos j H hp y a t H' out

include rowHistory switchHistory in
private theorem choose_history (n k pos : ℕ) (H : Transcript) (hp : pos = p+H.length)
    (y : Bits (k+n)) (a : (choose nodes n k pos y H).Path) (t : PublicTranscript n k) (H' : Transcript)
    (out : (choose nodes n k pos y H).report a = some (t,H')) :
    H' = H ++ encodeFrom pos t := by
  revert a
  rw [choose]
  intro a out
  obtain ⟨s,a⟩ := a
  change (branch nodes n k pos s y H).report a = some (t,H') at out
  exact branch_history nodes p rowHistory switchHistory n k pos s H hp y a t H' out

end HistoryProof

variable (ηhistory : ℝ) (historyPositive : 0 < ηhistory) (historyUpper : ηhistory ≤ 1/2)

local notation "historyNode" =>
  node P (r := r) (k := k) (p := p) (q := q) ηhistory historyPositive historyUpper

private theorem rewind_history_update (pos w : ℕ) (H : Transcript) (pivot : pos = p+H.length)
    (y : Bits (w+1)) (a : ((historyNode pos w H).rewind y).Path) (h : Bits w) (b : Bool)
    (next : Transcript) (out : ((historyNode pos w H).rewind y).report a = some (h,b,next)) :
    next = HistoryProof.extend pos H h b := by
  change ((V19CHVIdealStrategy.rewind (rows H) ηhistory historyPositive historyUpper y).report a).map
    (fun (u,c,_) => (u,c,appendReply p H u c)) = some (h,b,next) at out
  cases rep : (V19CHVIdealStrategy.rewind (rows H) ηhistory historyPositive historyUpper y).report a with
  | none => simp [rep] at out
  | some value =>
    rcases value with ⟨u,c,v⟩
    simp only [rep,Option.map_some] at out
    cases out
    rw [pivot]
    rfl

private theorem switch_history_update (pos w : ℕ) (H : Transcript) (pivot : pos = p+H.length)
    (a : (historyNode pos w H).recordThenRewind.Path) (h : Bits w) (b : Bool) (next : Transcript)
    (z : Bits (w+1)) (out : (historyNode pos w H).recordThenRewind.report a = some (h,b,next,z)) :
    next = HistoryProof.extend pos H h b := by
  change ((V19CHVIdealStrategy.recordThenRewind (fun u : Bits w => rows H u)
    ηhistory historyPositive historyUpper).report a).map
    (fun (u,c,_,v) => (u,c,appendReply p H u c,v)) = some (h,b,next,z) at out
  cases rep : (V19CHVIdealStrategy.recordThenRewind (fun u : Bits w => rows H u)
    ηhistory historyPositive historyUpper).report a with
  | none => simp [rep] at out
  | some value =>
    rcases value with ⟨u,c,_,v⟩
    simp only [rep,Option.map_some] at out
    cases out
    rw [pivot]
    rfl

/-- A successful fixed-plan report carries the input history followed by
the wire encoding of exactly the returned typed transcript. -/
theorem branch_report_history (n : ℕ) (s : Fin (n+1)) (H : Transcript) (y : Bits (k+n))
    (a : (V19CHVIdealStrategy.branch historyNode n k (p+H.length) s y H).Path)
    (t : PublicTranscript n k) (H' : Transcript)
    (out : (V19CHVIdealStrategy.branch historyNode n k (p+H.length) s y H).report a = some (t,H')) :
    H' = H ++ encodeFrom (p+H.length) t :=
  HistoryProof.branch_history historyNode p (rewind_history_update P ηhistory historyPositive historyUpper)
    (switch_history_update P ηhistory historyPositive historyUpper) n k (p+H.length) s H rfl y a t H' out

/-- Uniform plan selection preserves the exact transcript carried in
each successful Program report. -/
theorem choose_report_history (n : ℕ) (H : Transcript) (y : Bits (k+n))
    (a : (V19CHVIdealStrategy.choose historyNode n k (p+H.length) y H).Path)
    (t : PublicTranscript n k) (H' : Transcript)
    (out : (V19CHVIdealStrategy.choose historyNode n k (p+H.length) y H).report a = some (t,H')) :
    H' = H ++ encodeFrom (p+H.length) t :=
  HistoryProof.choose_history historyNode p (rewind_history_update P ηhistory historyPositive historyUpper)
    (switch_history_update P ηhistory historyPositive historyUpper) n k (p+H.length) H rfl y a t H' out

end ReportHistory

end
end OwfCommit.V19CHVPublicProgramScore
