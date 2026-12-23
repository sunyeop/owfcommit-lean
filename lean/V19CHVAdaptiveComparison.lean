import V19CHVDecodeFailure
import V19CHVPrefixStep

/-! Compare the actual public-history CHV prefix, including its
unmeasured binary responses, with the original native prefix. Failed
histories contribute zero and the plan's switch preserves the bank. -/
namespace OwfCommit.V19CHVAdaptiveComparison
open ClassicalInteraction InteractiveHashing Matrix V19HeavyParentInstrument V19CHVGlobalPadding
open V19CHVExecutionPrefix V19CHVNativeSchedule V19CHVHistoryAdvance V19CHVHistoryRouter
open V19CHVRetainedTag V19CHVBranchTransport V19CHVFullSpaceNode V19CHVPublicHistoryTrace
open V19CHVPublicSchedule V19CHVPrefixStep V19CHVAbsorbingHistory
open scoped Classical
noncomputable section
attribute [local instance] nodeFintype
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 1700

def linearScore {d : ℕ} (E : Operator d) : Operator d →ₗ[ℂ] ℂ where
  toFun ρ := (E * ρ).trace
  map_add' x y := by simp [Matrix.mul_add]
  map_smul' c x := by simp

variable {d : ℕ} {Q : Type} (P : (pos w : ℕ) → Q → Bits w → Program (Option (Bool × Q)) d)
  {r k p : ℕ} {q : Q} (η : ℝ) (hp : 0 < η) (hu : η ≤ 1/2)
  (T : PublicTranscript r k × Q → Operator d)
local notation "W" => Slot P r k p q
local notation "B" => Bank (Slot P r k p q)
local notation "Top" => Prefix P r k p q
local notation "phys" => V19CHVPublicSchedule.effect P (r := r) (k := k) (p := p) (q := q) η hp hu (V19CHVHistoryEffect.terminal P T)
local notation "pull" => V19CHVContinuationStep.pullback

def tests {m pos : ℕ} {ctrl : Q} (t : Top m pos ctrl) : TerminalTest d Q m k :=
  fun (tail,done) => linearScore (T (joinTyped P t tail,done))

private def native (m pos : ℕ) (plan : Plan m) (y : Bits (k+m)) (ctrl : Q) (f : TerminalTest d Q m k)
    (ρ : Operator d) : ℂ :=
  match plan with
  | none => normalScore P η hp hu m k pos y ctrl f ρ
  | some i => switchAtScore P η hp hu m k pos i y ctrl f ρ

def outcome (bank : B) {m pos : ℕ} {ctrl : Q} (t : Top m pos ctrl) (plan : Plan m)
    (y : Bits (k+m)) (ρ : Operator d) : ℂ :=
  (pull (phys m plan (wire P t) y) (bankInjection P bank) * ρ).trace

private theorem wrote_past {m pos : ℕ} {ctrl : Q} (bank : B) (t : Top (m+1) pos ctrl)
    (s : Workspace (P pos (k+m) ctrl)) (valid : Stored P bank t) :
    Stored P (writeTag P bank t s) t := by
  apply stored_past P bank _ t valid
  intro a past
  have ne : a ≠ depth P ((context P t).node (.inl ())) := by
    rintro rfl
    rw [here_depth] at past
    omega
  cases s <;> exact Function.update_of_ne ne _ _

private theorem wrote_tag {m pos : ℕ} {ctrl : Q} (bank : B) (t : Top (m+1) pos ctrl)
    (s : Workspace (P pos (k+m) ctrl)) : readRoot P (context P t) (writeTag P bank t s) = s := by
  cases s with
  | none => simp [readRoot,writeTag,Function.update_self,V19CHVHistoryRouter.decodeSlot_blank]
  | some record => exact readRoot_encoded P _ _ record (Function.update_self _ _ _)

private theorem group {m pos : ℕ} {ctrl : Q} (bank : B) (t : Top (m+1) pos ctrl)
    (stored : Stored P bank t) (blank : BlankFrom P bank (wire P t).length)
    (plan : Plan m) (y : Bits (k+m+1)) (h : Bits (k+m)) (s : Workspace (P pos (k+m) ctrl))
    (σ : Operator d)
    (ind : ∀ {pos' : ℕ} {ctrl' : Q} (b : B) (u : Top m pos' ctrl') (pl : Plan m) (z : Bits (k+m)) (τ : Operator d),
      Stored P b u → BlankFrom P b (wire P u).length →
      outcome P η hp hu T b u pl z τ = native P η hp hu m pos' pl z ctrl' (tests P T u) τ) :
    (pull (phys m plan (advance p (wire P t) y h) (Fin.tail y)) (bankInjection P (writeTag P bank t s)) * σ).trace =
      (live (P pos (k+m) ctrl) y h false s).elim 0 (fun a =>
        native P η hp hu m (pos+1) plan (Fin.tail y) a.control (prependTest (tests P T t) h a.bit) σ) := by
  cases ok : live (P pos (k+m) ctrl) y h false s with
  | none =>
    have null := V19CHVDecodeFailure.zero_continuation P (writeTag P bank t s) t (wrote_past P bank t s stored)
      η hp hu T y h s (wrote_tag P bank t s) ok plan (Fin.tail y)
    change (((bankInjection P _)ᴴ * _ * bankInjection P _) * σ).trace = 0
    dsimp only at null
    rw [null]
    simp
  | some a =>
    obtain ⟨_,eq⟩ := (live_some_iff _ y h false s a).mp ok
    subst s
    let u := t.snoc h a.path a.rank a.bit a.control a.report
    let post := put P bank t ⟨h,a.path,a.rank⟩
    have valid : Stored P post u := put_stored P bank t h a.path a.rank a.bit a.control a.report stored
    have empty : BlankFrom P post (wire P u).length := by
      simpa only [u,wire,List.length_append,List.length_cons,List.length_nil,Nat.zero_add] using
        put_blank P bank t ⟨h,a.path,a.rank⟩ blank
    have eh : wire P u = advance p (wire P t) y h := by
      simp only [wire,u,V19CHVPublicSchedule.advance,a.compatible,← (length_eq P t).2]
    have next := ind post u plan (Fin.tail y) σ valid empty
    unfold outcome at next
    rw [eh] at next
    exact next

private theorem keep_after {m pos : ℕ} {ctrl : Q} (t : Top (m+1) pos ctrl)
    (plan : Plan m) (y : Bits (k+m+1)) (h : Bits (k+m)) :
    ∀ v, Sectorwise (tagged P (depth P ((context P t).node (.inl ()))) v)
      (phys m plan (advance p (wire P t) y h) (Fin.tail y)) := by
  intro v
  apply effect_preserves_past P η hp hu _ (fun H a word _ => V19CHVHistoryEffect.terminal_keeps P T H a word)
  rw [advance_length,here_depth]
  omega

private theorem rewind_compare {m pos : ℕ} {ctrl : Q} (bank : B) (t : Top (m+1) pos ctrl)
    (stored : Stored P bank t) (blank : BlankFrom P bank (wire P t).length)
    (plan : Plan m) (y : Bits (k+m+1)) (ρ : Operator d)
    (ind : ∀ {pos' : ℕ} {ctrl' : Q} (b : B) (u : Top m pos' ctrl') (pl : Plan m) (z : Bits (k+m)) (τ : Operator d),
      Stored P b u → BlankFrom P b (wire P u).length →
      outcome P η hp hu T b u pl z τ = native P η hp hu m pos' pl z ctrl' (tests P T u) τ) :
    let E (h : Bits (k+m)) := phys m plan (advance p (wire P t) y h) (Fin.tail y)
    (pull (rewindEffect P η (wire P t) y E) (bankInjection P bank) * ρ).trace =
      rewindScore (P pos (k+m) ctrl) η hp hu y (fun h a =>
        native P η hp hu m (pos+1) plan (Fin.tail y) a.control (prependTest (tests P T t) h a.bit)) ρ := by
  dsimp only
  rw [← V19CHVContinuationStep.trace_embed,rewindEffect_trace,rewindScore,liveSum_accepted]
  apply Finset.sum_congr rfl
  intro h _
  refine (V19CHVPrefixStep.rewind_trace P bank t stored blank η hp hu y h false
    (phys m plan (advance p (wire P t) y h) (Fin.tail y)) ρ (keep_after P η hp hu T t plan y h)).trans ?_
  apply Finset.sum_congr rfl
  intro s _
  have g := group P η hp hu T bank t stored blank plan y h s
    (SourceRootReadout.branchOperator (rewindRow (P pos (k+m) ctrl) η hp hu y).instrument ⟨h,false,s⟩ ρ) ind
  cases e : live (P pos (k+m) ctrl) y h false s with
  | none => simpa only [e,Option.elim_none] using g
  | some a =>
    have same := ((live_some_iff _ y h false s a).mp e).2
    subst s
    simpa only [e,Option.elim_some] using g

private theorem switch_compare {m pos : ℕ} {ctrl : Q} (bank : B) (t : Top (m+1) pos ctrl)
    (stored : Stored P bank t) (blank : BlankFrom P bank (wire P t).length) (ρ : Operator d)
    (ind : ∀ {pos' : ℕ} {ctrl' : Q} (b : B) (u : Top m pos' ctrl') (pl : Plan m) (z : Bits (k+m)) (τ : Operator d),
      Stored P b u → BlankFrom P b (wire P u).length →
      outcome P η hp hu T b u pl z τ = native P η hp hu m pos' pl z ctrl' (tests P T u) τ) :
    let E (z : Bits (k+m+1)) (h : Bits (k+m)) := phys m none (advance p (wire P t) z h) (Fin.tail z)
    (pull (switchEffect P η hp hu (wire P t) E) (bankInjection P bank) * ρ).trace =
      switchScore (P pos (k+m) ctrl) η hp hu (fun z h a =>
        normalScore P η hp hu m k (pos+1) (Fin.tail z) a.control (prependTest (tests P T t) h a.bit)) ρ := by
  dsimp only
  rw [← V19CHVContinuationStep.trace_embed,switchEffect_trace,switchScore]
  apply Finset.sum_congr rfl
  intro z _
  rw [liveSum_accepted]
  apply Finset.sum_congr rfl
  intro h _
  dsimp only
  have step := V19CHVPrefixStep.switch_trace P bank t stored blank η hp hu z h false
    (phys m none (advance p (wire P t) z h) (Fin.tail z)) ρ (keep_after P η hp hu T t none z h)
  refine step.trans ?_
  apply Finset.sum_congr rfl
  intro s _
  have g := group P η hp hu T bank t stored blank none z h s
    (SourceRootReadout.branchOperator (switchRow (P pos (k+m) ctrl) η hp hu).instrument ⟨some z,⟨h,false,s⟩⟩ ρ) ind
  cases e : live (P pos (k+m) ctrl) z h false s with
  | none => simpa only [e,Option.elim_none] using g
  | some a =>
    have same := ((live_some_iff _ z h false s a).mp e).2
    subst s
    simpa only [e,Option.elim_some,native] using g

theorem from_prefix (m : ℕ) {pos : ℕ} {ctrl : Q} (bank : B) (t : Top m pos ctrl) (plan : Plan m)
    (y : Bits (k+m)) (ρ : Operator d) (stored : Stored P bank t) (blank : BlankFrom P bank (wire P t).length) :
    outcome P η hp hu T bank t plan y ρ = native P η hp hu m pos plan y ctrl (tests P T t) ρ := by
  induction m generalizing pos ctrl bank ρ with
  | zero =>
    have hit := decoded P bank t stored []
    simp only [List.append_nil,V19CHVStoppedHistory.decodeFrom,Option.map_some] at hit
    cases plan with
    | none =>
      change (((bankInjection P bank)ᴴ * V19CHVHistoryEffect.terminal P T (wire P t) *
        bankInjection P bank) * ρ).trace = _
      rw [V19CHVHistoryEffect.terminal_insert,hit]
      rfl
    | some i => exact i.elim0
  | succ m ih =>
    cases plan with
    | none => exact rewind_compare P η hp hu T bank t stored blank none y ρ (fun b u pl z τ => ih b u pl z τ)
    | some i =>
      refine Fin.cases ?_ (fun j => ?_) i
      · exact switch_compare P η hp hu T bank t stored blank ρ (fun b u pl z τ => ih b u pl z τ)
      · exact rewind_compare P η hp hu T bank t stored blank (some j) y ρ (fun b u pl z τ => ih b u pl z τ)

/-- Each of the original strategy choices gives exactly the same
terminal score when the public-only sender starts in the blank bank. -/
theorem branch (choice : Fin (r+1)) (y : Bits (k+r)) (ρ : Operator d) :
    ((phys r (Plan.fromChoice choice) [] y) * embed (bankInjection P (fun _ => 0)) ρ).trace =
      branchScore P η hp hu r k p choice y q (fun out => linearScore (T out)) ρ := by
  rw [V19CHVContinuationStep.trace_embed]
  have h := from_prefix P η hp hu T r (fun _ => 0) (.start : Top r p q) (Plan.fromChoice choice)
    y ρ trivial (fun _ _ => rfl)
  refine h.trans ?_
  refine Fin.cases ?_ (fun i => ?_) choice <;> rfl

theorem choose (y : Bits (k+r)) (ρ : Operator d) :
    ((chooseEffect P (p := p) (q := q) η hp hu (V19CHVHistoryEffect.terminal P T) r [] y) *
      embed (bankInjection P (fun _ => 0)) ρ).trace =
      chooseScore P η hp hu r k p y q (fun out => linearScore (T out)) ρ := by
  rw [chooseEffect_trace,chooseScore,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← effect_trace,branch P η hp hu T i y ρ]
  rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_fin, Nat.cast_add, Nat.cast_one]

end
end OwfCommit.V19CHVAdaptiveComparison
