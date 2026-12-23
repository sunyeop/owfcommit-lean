import V19MarkedHeader
import V19MarkedMass
import V19NoHitGap

/-! Split the complete frozen component test into its no-hit sector and
its original-weight first-hit sectors. -/
namespace OwfCommit.V19MarkedDecomposition

open NativeSenderOpening TwoPhaseCommitment CompilerTarget V19PrivateStopping
open V19RecordedFirstHit V19KeyInjection V19MarkedMass
open scoped Classical ENNReal
noncomputable section

variable {C : Circuit} (D : Recording C) (A : Schedule) (n : ℕ) (R : PublicStop.Rule)
  (choose : Predicate D A n) (negate : Bool) (normal : A.normal n = true)
  (component : Fin (A.componentsPred n+1))
private abbrev P := R.protocol A.copies.protocol

/-- The scheduled copies containing the selected component's repetitions. -/
def componentCopies : Fin (A.repetitionsPred n + 1) ↪ Fin (A.copies.count n) where
  toFun j := (A.copies.pair n).symm (component,j)
  inj' _ _ eq := congrArg Prod.snd ((A.copies.pair n).symm.injective eq)

private def shareIndex (t : OpeningTest) : Fin (A.copies.honestOpening.shareLabels t n).length :=
  ⟨component.val, by
    rw [HonestOpeningRealization.shareLabels_length]
    change component.val < if A.normal n then A.componentsPred n + 1 else 1
    rw [ite_eq_left normal]
    exact component.isLt⟩

/-- The canonical native test of the selected share on a terminal state. -/
def nativeTest (p : V19FirstHitContinuation.Native (C := C) A n R) (b : Bool) : PMF Bool :=
  let t := localTest C (P A R) n p
  OpeningHybrid.share t (P A R) n (A.copies.honestOpening.shareLabels t n) negate
    (shareIndex A n normal component t) b

private def rowTest (p : Row D) (b : Bool) : PMF Bool :=
  nativeTest A n R negate normal component ⟨fun _ => false,p.transcript,p.control,p.state⟩ b

private abbrev active := componentActive A n component

/-- The full frozen experiment keeps the sender state on both hit and
no-hit histories and gives aborted rows zero score. -/
def frozenTest (b : Bool) : PMF Bool :=
  V19NoHitGap.score (V19RecordedFirstHit.fairRun D A n R choose (active A n component))
    Snapshot.row (rowTest D A n R negate normal component) b

variable {H : NativeTargetHash.Family} {W : ℕ}
  (slots : D.Memory → Fin (A.copies.count n) → V19RecordedRun.Slots H n W)

/-- The native terminal score attached to a draw for a single marked copy. -/
def drawTest (u : V19MarkedDraw.Draw (C := C) (F := H) A n R W) (b : Bool) : PMF Bool :=
  match u.2.2 with
  | none => PMF.pure false
  | some p => nativeTest A n R negate normal component p b

/-- The signed native marked gap uses the original probability of each
history, with no conditioning on its selected mark or survival. -/
def rawMarkedGap (i : Fin (A.copies.count n)) : ℝ :=
  mean (V19MarkedDraw.fair D A n R choose (active A n component) slots i)
    (V19MarkedDraw.index D A n R choose (active A n component) slots i)
    (fun u => ((drawTest A n R negate normal component u false) true).toReal -
      ((drawTest A n R negate normal component u true) true).toReal)

private theorem probability_mean {X : Type} {k : ℕ} (μ : PMF X) (e : Fin k ≃ μ.support)
    (q : X → PMF Bool) : ((μ.bind q) true).toReal = mean μ e (fun x => (q x true).toReal) := by
  rw [ProverResponseLaw.Sectors.bind_support μ e, ENNReal.toReal_sum]
  · simp only [mean, ProverResponseLaw.prefixWeight, ENNReal.toReal_mul]
  · exact fun i _ => ENNReal.mul_ne_top (μ.apply_ne_top _) ((q _).apply_ne_top _)

private theorem mean_add {X : Type} {k : ℕ} (μ : PMF X) (e : Fin k ≃ μ.support) (f g : X → ℝ) :
    mean μ e (fun x => f x + g x) = mean μ e f + mean μ e g := by
  simp only [mean,mul_add,Finset.sum_add_distrib]

private theorem mean_sub {X : Type} {k : ℕ} (μ : PMF X) (e : Fin k ≃ μ.support) (f g : X → ℝ) :
    mean μ e (fun x => f x - g x) = mean μ e f - mean μ e g := by
  simp only [mean,mul_sub,Finset.sum_sub_distrib]

private theorem mean_sum {X J : Type} [Fintype J] {k : ℕ} (μ : PMF X) (e : Fin k ≃ μ.support) (f : J → X → ℝ) :
    mean μ e (fun x => ∑ j, f j x) = ∑ j, mean μ e (f j) := by
  simp only [mean,Finset.mul_sum]
  exact Finset.sum_comm

private abbrev μ := V19MarkedDraw.full D A n R choose (active A n component)

private theorem fair_map : V19RecordedFirstHit.fairRun D A n R choose (active A n component) =
    (μ D A n R choose component).map Prod.snd := by
  simp only [V19RecordedFirstHit.fairRun,V19MarkedDraw.full,PMF.map_bind,PMF.map_comp]
  apply congrArg ((PMF.uniformOfFintype (Tape A n)).bind)
  funext tape
  rw [show Prod.snd ∘ (fun s : Snapshot D A n => (tape,s)) = id from rfl, PMF.map_id]

private def snapshotScore (read : Snapshot D A n → Option (Row D)) (b : Bool) (s : Snapshot D A n) : PMF Bool :=
  match read s with
  | none => PMF.pure false
  | some p => rowTest D A n R negate normal component p b

private theorem point (u : V19MarkedDraw.Joint D A n)
    (hs : u ∈ (μ D A n R choose component).support) (b : Bool) :
    ((snapshotScore D A n R negate normal component Snapshot.row b u.2) true).toReal =
      ((snapshotScore D A n R negate normal component (pending D A n) b u.2) true).toReal +
        ∑ j, ((drawTest A n R negate normal component
          (V19MarkedDraw.read D A n R slots (componentCopies A n component j) u.1 u.2) b) true).toReal := by
  rcases u with ⟨tape,s⟩
  cases row : s.row with
  | none =>
    have zero (j : Fin (A.repetitionsPred n + 1)) : ((drawTest A n R negate normal component
        (V19MarkedDraw.read D A n R slots (componentCopies A n component j) tape s) b) true).toReal = 0 := by
      unfold V19MarkedDraw.read V19MarkedDraw.readSelected V19FirstHitContinuation.project
      cases found : atCopy D A n (componentCopies A n component j) s <;>
        simp [drawTest,senderPosition,row]
    simp [snapshotScore,pending,row,zero]
  | some p =>
    cases mark : s.firstHit with
    | none =>
      simp [snapshotScore,pending,row,mark,drawTest,V19MarkedDraw.read,V19MarkedDraw.readSelected,
        V19FirstHitContinuation.project,atCopy]
    | some h =>
      have facts := V19MarkedHeader.full_facts D A n R choose (active A n component) hs mark row
      have select : (A.copies.pair n h.copy).1 = component := of_decide_eq_true facts.activeCopy
      let j : Fin (A.repetitionsPred n+1) := (A.copies.pair n h.copy).2
      have copy : h.copy = componentCopies A n component j := by
        apply (A.copies.pair n).injective
        change (A.copies.pair n) h.copy = (A.copies.pair n) ((A.copies.pair n).symm (component,j))
        rw [Equiv.apply_symm_apply]
        exact Prod.ext select rfl
      have val (a : Fin (A.repetitionsPred n+1)) : ((drawTest A n R negate normal component
          (V19MarkedDraw.read D A n R slots (componentCopies A n component a) tape s) b) true).toReal =
          if h.copy = componentCopies A n component a then ((rowTest D A n R negate normal component p b) true).toReal
          else 0 := by
        by_cases atCopy : h.copy = componentCopies A n component a
        · simp only [atCopy,ite_true,V19MarkedDraw.read,V19MarkedDraw.readSelected,V19FirstHitContinuation.project,
            V19RecordedFirstHit.atCopy,mark,Option.filter,decide_true,Option.map_some,senderPosition,row,drawTest]
          rfl
        · simp [atCopy,V19MarkedDraw.read,V19MarkedDraw.readSelected,V19FirstHitContinuation.project,
            V19RecordedFirstHit.atCopy,mark,Option.filter,drawTest]
      have noScore : ((PMF.pure false) true).toReal = 0 := by simp
      simp only [snapshotScore,pending,row,mark,Option.isNone_some,Bool.false_eq_true,ite_false,noScore,zero_add,val]
      rw [Finset.sum_eq_single j]
      · simp [copy]
      · intro a _ different
        have miss : h.copy ≠ componentCopies A n component a := fun same =>
          different ((componentCopies A n component).injective (same.symm.trans copy))
        simp [miss]
      · simp

private theorem score_mean {k : ℕ} (e : Fin k ≃ (μ D A n R choose component).support)
    (read : Snapshot D A n → Option (Row D)) (b : Bool) :
    ((V19NoHitGap.score (V19RecordedFirstHit.fairRun D A n R choose (active A n component)) read
      (rowTest D A n R negate normal component) b) true).toReal =
      mean (μ D A n R choose component) e
        (fun u => ((snapshotScore D A n R negate normal component read b u.2) true).toReal) := by
  rw [V19NoHitGap.score, fair_map D A n R choose component, PMF.bind_map, probability_mean _ e]
  apply congrArg (mean (μ D A n R choose component) e)
  funext u
  cases h : read u.2 <;> simp [Function.comp_apply,snapshotScore,h]

private theorem frozen_probability (b : Bool) :
    ((frozenTest D A n R choose negate normal component b) true).toReal =
      ((V19NoHitGap.componentTest D A n R choose negate normal component b) true).toReal +
        ∑ j : Fin (A.repetitionsPred n+1),
          mean (V19MarkedDraw.fair D A n R choose (active A n component) slots (componentCopies A n component j))
            (V19MarkedDraw.index D A n R choose (active A n component) slots (componentCopies A n component j))
            (fun u => ((drawTest A n R negate normal component u b) true).toReal) := by
  let M := μ D A n R choose component
  let := (V19MarkedDraw.full_finite D A n R choose (active A n component)).fintype
  let e := (Fintype.equivFin M.support).symm
  have main := score_mean D A n R choose negate normal component e Snapshot.row b
  have none := score_mean D A n R choose negate normal component e (pending D A n) b
  change ((frozenTest D A n R choose negate normal component b) true).toReal = _ at main
  change ((V19NoHitGap.componentTest D A n R choose negate normal component b) true).toReal = _ at none
  rw [main,none]
  simp_rw [mean_map M e _ (V19MarkedDraw.fair_eq_map D A n R choose (active A n component) slots _)]
  rw [← mean_sum,← mean_add]
  unfold mean
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun v : ℝ => ProverResponseLaw.prefixWeight M e j * v)
    (point D A n R choose negate normal component slots (e j).val (e j).property b)

/-- No-hit and first-hit histories partition the frozen share score.
Every summand keeps the probability it has in the actual interaction. -/
theorem frozen_gap :
    ((frozenTest D A n R choose negate normal component false) true).toReal -
      ((frozenTest D A n R choose negate normal component true) true).toReal =
      (((V19NoHitGap.componentTest D A n R choose negate normal component false) true).toReal -
        ((V19NoHitGap.componentTest D A n R choose negate normal component true) true).toReal) +
      ∑ j : Fin (A.repetitionsPred n+1),
        rawMarkedGap D A n R choose negate normal component slots (componentCopies A n component j) := by
  rw [frozen_probability D A n R choose negate normal component slots false,
    frozen_probability D A n R choose negate normal component slots true]
  simp only [rawMarkedGap,mean_sub,Finset.sum_sub_distrib]
  abel

end
end OwfCommit.V19MarkedDecomposition
