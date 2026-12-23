import V19NPApproximateOpening

/-! Approximation of a measured adaptive sender through its local
instruments. Continuations are effects on the private register after the
reported public packet, so the bound does not compare posterior labels. -/
namespace OwfCommit.V19NPApproximatePrefix

open Matrix ClassicalInteraction ProverInstruments
open scoped Classical ComplexOrder ENNReal

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

structure Effect (d : ℕ) where
  op : Operator d
  pos : op.PosSemidef
  comp : (1-op).PosSemidef

def Effect.zero (d : ℕ) : Effect d := ⟨0,PosSemidef.zero,by simpa using (PosSemidef.one (n := Fin d) (R := ℂ))⟩

def Effect.trace {d : ℕ} (e : Effect d) (ρ : Operator d) : ℝ := (e.op * ρ).trace.re

section Action

variable {C : Type} {d : ℕ} (A : Action C d)

private def adjoint (future : Option (Message × C) → Operator d) : Operator d :=
  ∑ i, ∑ j, (A.instrument.kraus i j)ᴴ * future (A.report i) * A.instrument.kraus i j

private theorem adjoint_pos (future : Option (Message × C) → Operator d)
    (positive : ∀ result, (future result).PosSemidef) : (adjoint A future).PosSemidef :=
  Matrix.posSemidef_sum _ fun i _ => Matrix.posSemidef_sum _ fun j _ =>
    (positive _).conjTranspose_mul_mul_same (A.instrument.kraus i j)

private theorem adjoint_comp (future : Option (Message × C) → Operator d) :
    adjoint A (fun r => 1-future r) = 1-adjoint A future := by
  simp only [adjoint,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Finset.sum_sub_distrib,
    A.instrument.complete]

/-- Pull a report-dependent next test through the actual sender instrument. -/
def pullback (future : Option (Message × C) → Effect d) : Effect d where
  op := adjoint A fun r => (future r).op
  pos := adjoint_pos A _ fun r => (future r).pos
  comp := adjoint_comp A _ ▸ adjoint_pos A _ fun r => (future r).comp

theorem pullback_trace (future : Option (Message × C) → Effect d) (ρ : State d) :
    (pullback A future).trace ρ.density = ∑ i, (future (A.report i)).trace (A.branch ρ i) := by
  simp only [Effect.trace,pullback,adjoint,Action.branch,Matrix.sum_mul,Matrix.mul_sum,Matrix.trace_sum,
    Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simpa only [Matrix.mul_assoc] using congrArg Complex.re
    (Matrix.trace_mul_cycle ((future (A.report i)).op * A.instrument.kraus i j) ρ.density
      (A.instrument.kraus i j)ᴴ).symm

private theorem trace_smul {d : ℕ} (X : Effect d) (p : ℝ) (ρ : Operator d) :
    X.trace (p • ρ) = p * X.trace ρ := by
  unfold Effect.trace
  simp [Matrix.trace_smul,Complex.real_smul]

/-- Its Born value uses the original branch probability times the actual
normalized posterior, including the convention for a zero outcome. -/
theorem pullback_posterior (future : Option (Message × C) → Effect d) (ρ : State d) :
    (pullback A future).trace ρ.density = ∑ i, (A.outcomeLaw ρ i).toReal *
      (future (A.report i)).trace (A.posterior ρ i).density := by
  rw [pullback_trace]
  apply Finset.sum_congr rfl
  intro i _
  rw [← trace_smul,A.weighted_posterior]

private theorem outcome_mass (ρ : State d) : ∑ i, (A.outcomeLaw ρ i).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun i _ => (A.outcomeLaw ρ).apply_ne_top i),
    ← tsum_fintype (L := SummationFilter.unconditional (Fin A.outcomes)),
    (A.outcomeLaw ρ).tsum_coe,ENNReal.toReal_one]

theorem change_future (E F : Option (Message × C) → Effect d) (ρ : State d) (ε : ℝ)
    (gap : ∀ r (p : State d), |(E r).trace p.density - (F r).trace p.density| ≤ ε) :
    |(pullback A E).trace ρ.density - (pullback A F).trace ρ.density| ≤ ε := by
  rw [pullback_posterior,pullback_posterior,← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  calc
    _ ≤ ∑ i, |(A.outcomeLaw ρ i).toReal * ((E (A.report i)).trace (A.posterior ρ i).density -
      (F (A.report i)).trace (A.posterior ρ i).density)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (A.outcomeLaw ρ i).toReal * ε := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left (gap _ _) ENNReal.toReal_nonneg
    _ = ε := by rw [← Finset.sum_mul,outcome_mass,one_mul]

/-- Distance between two local report instruments tested on the same
input with arbitrary report-dependent effects on their quantum output. -/
def ActionError (B : Action C d) (ε : ℝ) : Prop :=
  ∀ (ρ : State d) (future : Option (Message × C) → Effect d),
    |(pullback A future).trace ρ.density - (pullback B future).trace ρ.density| ≤ ε

end Action

section Interaction

variable {C : Type} {d : ℕ} (P : BitProtocol) (n : ℕ) (live : Transcript → Bool)
  (tape : Bits (P.receiverCoins n))

def checked (t : Transcript) (future : Transcript → C → Effect d) : Option (Message × C) → Effect d
  | none => Effect.zero d
  | some (word,c) =>
    let next := t ++ [(word,P.reply n tape t word)]
    if live next then future next c else Effect.zero d

def continuation (send : ℕ → Transcript → C → Action C d) (terminal : Transcript → C → Effect d) :
    (remaining clock : ℕ) → Transcript → C → Effect d
  | 0, _, t, c => terminal t c
  | k+1, j, t, c => pullback (send j t c)
    (checked P n live tape t (continuation send terminal k (j+1)))

/-- All sender calls use the original receiver reply and public stop.
The per-call instrument errors add even when the reports choose different
continuations and change both private control and the public transcript. -/
theorem continuation_error (I B : ℕ → Transcript → C → Action C d)
    (E F : Transcript → C → Effect d) (δ η : ℝ)
    (δpos : 0 ≤ δ) (ηpos : 0 ≤ η)
    (actions : ∀ j t c, ActionError (I j t c) (B j t c) δ)
    (terminals : ∀ t c (ρ : State d), |(E t c).trace ρ.density - (F t c).trace ρ.density| ≤ η)
    (k j : ℕ) (t : Transcript) (c : C) (ρ : State d) :
    |(continuation P n live tape I E k j t c).trace ρ.density -
      (continuation P n live tape B F k j t c).trace ρ.density| ≤ k*δ+η := by
  induction k generalizing j t c ρ with
  | zero => simpa only [continuation,Nat.cast_zero,zero_mul,zero_add] using terminals t c ρ
  | succ k ih =>
    let G := checked P n live tape t (continuation P n live tape I E k (j+1))
    let H := checked P n live tape t (continuation P n live tape B F k (j+1))
    have zero : 0 ≤ (k : ℝ)*δ + η := by positivity
    have future : ∀ r (p : State d), |(G r).trace p.density - (H r).trace p.density| ≤ k*δ+η := by
      intro r p
      cases r with
      | none => simpa [G,H,checked] using zero
      | some r =>
        obtain ⟨word,c'⟩ := r
        by_cases go : live (t ++ [(word,P.reply n tape t word)]) = true
        · simpa [G,H,checked,go] using ih (j+1) (t ++ [(word,P.reply n tape t word)]) c' p
        · simpa [G,H,checked,go] using zero
    change |(pullback (I j t c) G).trace ρ.density - (pullback (B j t c) H).trace ρ.density| ≤ _
    exact (abs_sub_le _ ((pullback (B j t c) G).trace ρ.density) _).trans
      ((add_le_add (actions j t c ρ G) (change_future (B j t c) G H ρ _ future)).trans_eq (by push_cast; ring))

end Interaction

section MeasuredRun

open NativeSenderOpening PrefixExecution

private def mean {X : Type} (μ : PMF X) (f : X → ℝ) : ℝ := ∑' x, (μ x).toReal * f x

private theorem mean_on {X : Type} (μ : PMF X) (f : X → ℝ) (s : Finset X) (inc : μ.support ⊆ ↑s) :
    mean μ f = ∑ x ∈ s, (μ x).toReal * f x := by
  apply tsum_eq_sum
  intro x missing
  have zero : μ x = 0 := not_ne_iff.mp (fun h => missing (inc ((PMF.mem_support_iff _ _).mpr h)))
  simp [zero]

private theorem mean_pure {X : Type} (x : X) (f : X → ℝ) : mean (PMF.pure x) f = f x := by
  rw [mean_on _ _ {x} (by simp [PMF.support_pure])]
  simp

private theorem mean_bind {X Y : Type} (μ : PMF X) (ν : X → PMF Y) (f : Y → ℝ)
    (base : μ.support.Finite) (finite : ∀ x ∈ μ.support, (ν x).support.Finite) :
    mean (μ.bind ν) f = mean μ (fun x => mean (ν x) f) := by
  let s := base.toFinset
  have hs (x : X) : x ∈ s ↔ x ∈ μ.support := base.mem_toFinset
  let t := (base.biUnion finite).toFinset
  have ht (x : X) (hx : x ∈ s) : (ν x).support ⊆ ↑t := by
    intro y mem
    apply (base.biUnion finite).mem_toFinset.mpr
    exact Set.mem_iUnion₂.mpr ⟨x,(hs x).mp hx,mem⟩
  have outside (x : X) (h : x ∉ s) : μ x = 0 :=
    not_ne_iff.mp (fun ne => h ((hs x).mpr ((PMF.mem_support_iff _ _).mpr ne)))
  have atom (y : Y) : ((μ.bind ν) y).toReal = ∑ x ∈ s, (μ x).toReal * (ν x y).toReal := by
    rw [PMF.bind_apply,tsum_eq_sum (s := s) (fun x h => by rw [outside x h,zero_mul]),
      ENNReal.toReal_sum (fun x _ => ENNReal.mul_ne_top (μ.apply_ne_top _) ((ν x).apply_ne_top _))]
    simp only [ENNReal.toReal_mul]
  rw [mean_on _ _ t (by intro y h; obtain ⟨x,hx,hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
                        exact ht x ((hs x).mpr hx) hy),mean_on μ _ s (fun x hx => (hs x).mpr hx)]
  simp_rw [atom,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro x hx
  rw [mean_on (ν x) f t (ht x hx),Finset.mul_sum]

private theorem mean_map {X Y : Type} (μ : PMF X) (g : X → Y) (f : Y → ℝ) (base : μ.support.Finite) :
    mean (μ.map g) f = mean μ (fun x => f (g x)) := by
  rw [← PMF.bind_pure_comp,mean_bind μ _ _ base (fun x _ => by simp [PMF.support_pure])]
  simp only [Function.comp_apply,mean_pure]

private theorem finite_map {X Y : Type} (μ : PMF X) (f : X → Y) (h : μ.support.Finite) :
    (μ.map f).support.Finite := by rw [PMF.support_map]; exact h.image _

variable (B : Circuit) (P : BitProtocol) (n : ℕ) (live : Transcript → Bool)

private abbrev Pos := Position B P n

private theorem finite_action (j : ℕ) (p : Pos B P n) :
    ((B.send j p.transcript p.control).run p.state).support.Finite :=
  finite_map _ _ (Set.toFinite _)

private theorem finite_advance (j : ℕ) (o : Option (Pos B P n)) :
    ((process B P n live).advance j o).support.Finite := by
  rcases o with _ | p
  · simp [Process.advance]
  · exact finite_map _ _ (finite_action B P n j p)

def remaining : (k j : ℕ) → Option (Pos B P n) → PMF (Option (Pos B P n))
  | 0, _, o => PMF.pure o
  | k+1, j, o => ((process B P n live).advance j o).bind (remaining k (j+1))

private theorem finite_remaining (k j : ℕ) (o : Option (Pos B P n)) :
    (remaining B P n live k j o).support.Finite := by
  induction k generalizing j o with
  | zero => simp [remaining]
  | succ k ih =>
    rw [remaining,PMF.support_bind]
    exact (finite_advance B P n live j o).biUnion (fun x _ => ih (j+1) x)

private theorem remaining_add (a b j : ℕ) (o : Option (Pos B P n)) :
    remaining B P n live (a+b) j o =
      (remaining B P n live a j o).bind (remaining B P n live b (j+a)) := by
  induction a generalizing j o with
  | zero => simp [remaining]
  | succ a ih =>
    rw [show a+1+b = a+b+1 by omega,remaining,remaining,PMF.bind_bind]
    apply congrArg (PMF.bind _)
    funext x
    rw [ih]
    simp [Nat.add_comm,Nat.add_left_comm]

theorem run_remaining (k : ℕ) :
    (process B P n live).run k =
      ((process B P n live).run 0).bind (remaining B P n live k 0) := by
  induction k with
  | zero => simp [remaining,PMF.bind_pure]
  | succ k ih =>
    change ((process B P n live).run k).bind ((process B P n live).advance k) = _
    rw [ih,PMF.bind_bind]
    apply congrArg (PMF.bind _)
    funext o
    rw [remaining_add B P n live k 1 0 o]
    apply congrArg (PMF.bind _)
    funext x
    simp [remaining,PMF.bind_pure]

def terminalScore (finish : Transcript → B.Control → Effect B.memory) : Option (Pos B P n) → ℝ
  | none => 0
  | some p => (finish p.transcript p.control).trace p.state.density

private theorem remaining_score (finish : Transcript → B.Control → Effect B.memory)
    (k j : ℕ) (o : Option (Pos B P n)) :
    mean (remaining B P n live k j o) (terminalScore B P n finish) =
      o.elim 0 (fun p => (continuation P n live p.tape B.send finish k j p.transcript p.control).trace p.state.density) := by
  induction k generalizing j o with
  | zero =>
    rw [remaining,mean_pure]
    cases o <;> rfl
  | succ k ih =>
    rw [remaining,mean_bind _ _ _ (finite_advance B P n live j o) (fun q _ => finite_remaining B P n live k (j+1) q)]
    simp_rw [ih]
    cases o with
    | none => simp [Process.advance,mean_pure]
    | some p =>
      let V := fun q : Option (Pos B P n) => q.elim 0 (fun s =>
        (continuation P n live s.tape B.send finish k (j+1) s.transcript s.control).trace s.state.density)
      let a := B.send j p.transcript p.control
      change mean ((a.run p.state).map (reply B P n live p)) V = _
      rw [mean_map _ _ _ (finite_action B P n j p),Action.run,mean_map _ _ _ (Set.toFinite _)]
      change mean (a.outcomeLaw p.state) _ = _
      unfold mean
      rw [tsum_fintype]
      change _ = (pullback a (checked P n live p.tape p.transcript
        (continuation P n live p.tape B.send finish k (j+1)))).trace p.state.density
      rw [pullback_posterior]
      apply Finset.sum_congr rfl
      intro i _
      apply congrArg ((a.outcomeLaw p.state i).toReal * ·)
      change V (reply B P n live p ((a.report i).map fun (w,c) => (w,c,a.posterior p.state i))) =
        (checked P n live p.tape p.transcript (continuation P n live p.tape B.send finish k (j+1))
          (a.report i)).trace (a.posterior p.state i).density
      cases r : a.report i with
      | none => simp [V,reply,checked,Effect.trace,Effect.zero]
      | some r' =>
        obtain ⟨w,c⟩ := r'
        by_cases checks : live (p.transcript ++ [(w,P.reply n p.tape p.transcript w)]) = true
        · simp [V,reply,exchange,checked,checks]
        · simp [V,reply,exchange,checked,checks,Effect.trace,Effect.zero]

theorem mean_run (finish : Transcript → B.Control → Effect B.memory) (k : ℕ) :
    mean ((process B P n live).run k) (terminalScore B P n finish) =
      ∑ tape : Bits (P.receiverCoins n), ((PMF.uniformOfFintype (Bits (P.receiverCoins n))) tape).toReal *
        (continuation P n live tape B.send finish k 0 [] B.control).trace B.initial.density := by
  rw [run_remaining B P n live k,mean_bind _ _ _ (by
    exact finite_map _ _ (finite_map _ _ (Set.toFinite _))) (fun o _ => finite_remaining B P n live k 0 o)]
  simp_rw [remaining_score]
  simp only [Process.run,process,PMF.map_comp]
  rw [mean_map _ _ _ (Set.toFinite _)]
  unfold mean
  rw [tsum_fintype]
  rfl

theorem mean_index (finish : Transcript → B.Control → Effect B.memory) :
    mean (NativeSenderOpening.run B P n live) (terminalScore B P n finish) =
      ∑ i, ProverResponseLaw.prefixWeight (NativeSenderOpening.run B P n live) (index B P n live) i *
        terminalScore B P n finish ((index B P n live i).val) := by
  let μ := NativeSenderOpening.run B P n live
  let e := index B P n live
  change (∑' x, (μ x).toReal * terminalScore B P n finish x) = ∑ i, (μ (e i).val).toReal * _
  rw [← tsum_fintype (L := SummationFilter.unconditional _),
    e.tsum_eq (fun x : μ.support => (μ x.val).toReal * terminalScore B P n finish x.val)]
  symm
  apply tsum_subtype_eq_of_support_subset (s := μ.support)
    (f := fun x : Option (Pos B P n) => (μ x).toReal * terminalScore B P n finish x)
  intro x h
  exact (PMF.mem_support_iff _ _).mpr (fun zero => h (by simp [zero]))

end MeasuredRun

section Opening

open NativeSenderOpening V19NPApproximateOpening V19InverterGateError V19NPLocalOpening
open private OwfCommit.V19NPApproximateOpening.effectBefore OwfCommit.V19NPApproximateOpening.effectBefore_pos
  OwfCommit.V19NPApproximateOpening.effectBefore_compl OwfCommit.V19NPApproximateOpening.arm_trace
  from V19NPApproximateOpening
open private OwfCommit.V19InverterGateError.effect_gap from V19InverterGateError

private def terminalEffect (B : Circuit) (P : BitProtocol) (n : ℕ) (b : Bool)
    (t : Transcript) (c : B.Control) : Effect B.memory :=
  let read := readEffect (B.distinguish t c) true
  let verify := fun i => P.verify n t (B.bit t c i) (B.witness t c i)
  let E := OwfCommit.V19NPApproximateOpening.effectBefore read verify (B.bit t c) b
  let G := B.prepare t c
  ⟨G.pullback E,
    G.pullback_pos (OwfCommit.V19NPApproximateOpening.effectBefore_pos (readEffect_pos _ true) _ _ _),
    G.pullback_complement_pos
      (OwfCommit.V19NPApproximateOpening.effectBefore_compl (readEffect_le_one _) _ _ _)⟩

private theorem terminal_effect_score (B : Circuit) (P : BitProtocol) (n : ℕ) (b : Bool)
    (p : Position B P n) :
    (terminalEffect B P n b p.transcript p.control).trace p.state.density =
      OpeningMixture.score (localTest B P n p) P n b := by
  rw [← openingTest_score,OwfCommit.V19NPApproximateOpening.arm_trace]
  simp only [terminalEffect,Effect.trace,localTest,OutputChannel.Channel.trace_dual]

private theorem score_effect (B : Circuit) (P : BitProtocol) (n : ℕ) (live : Transcript → Bool) (b : Bool) :
    OpeningMixture.score (test B P n live) P n b =
      ∑ tape : Bits (P.receiverCoins n), ((PMF.uniformOfFintype (Bits (P.receiverCoins n))) tape).toReal *
        (continuation P n live tape B.send (terminalEffect B P n b) (P.rounds n) 0 [] B.control).trace B.initial.density := by
  rw [← mean_run B P n live (terminalEffect B P n b) (P.rounds n),mean_index,score_test]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (ProverResponseLaw.prefixWeight (NativeSenderOpening.run B P n live) (index B P n live) i * ·)
  rcases q : (index B P n live i).val with _ | p
  · change ((0 : Operator 1) * _).trace.re = 0
    simp
  · exact (terminal_effect_score B P n b p).symm

/-- The ideal sender can have its own initial state and each local send
instrument. The registered actual sender uses the same public label types. -/
structure SenderCode (B : Circuit) extends OpeningCode B where
  initial : State B.memory
  send : ℕ → Transcript → B.Control → Action B.Control B.memory
  initialError : ℝ
  sendError : ℝ
  sendNonneg : 0 ≤ sendError
  initialClose : distance initial B.initial ≤ initialError
  sendClose : ∀ j t c, ActionError (send j t c) (B.send j t c) sendError

namespace SenderCode

variable {B : Circuit} (L : SenderCode B)

def ideal : Circuit := { L.toOpeningCode.ideal with initial := L.initial, send := L.send }

theorem score_error (P : BitProtocol) (n : ℕ) (live : Transcript → Bool) (ε : ℝ)
    (nonneg : 0 ≤ ε) (cost : ∀ t c, (L.prepare t c).error + L.readError ≤ ε) (b : Bool) :
    |OpeningMixture.score (test L.ideal P n live) P n b - OpeningMixture.score (test B P n live) P n b| ≤
      (P.rounds n : ℝ) * L.sendError + ε + L.initialError := by
  let μ := PMF.uniformOfFintype (Bits (P.receiverCoins n))
  let R := (P.rounds n : ℝ) * L.sendError + ε + L.initialError
  have each (tape : Bits (P.receiverCoins n)) :
      |(continuation P n live tape L.send (terminalEffect L.ideal P n b) (P.rounds n) 0 [] B.control).trace L.initial.density -
        (continuation P n live tape B.send (terminalEffect B P n b) (P.rounds n) 0 [] B.control).trace B.initial.density| ≤ R := by
    let Z := continuation P n live tape B.send (terminalEffect B P n b) (P.rounds n) 0 [] B.control
    have atSameInput := continuation_error P n live tape L.send B.send
      (terminalEffect L.ideal P n b) (terminalEffect B P n b) L.sendError ε L.sendNonneg nonneg L.sendClose
      (fun t c ρ => by
        let p : Position B P n := ⟨tape,t,c,ρ⟩
        let pi : Position L.ideal P n := ⟨tape,t,c,ρ⟩
        rw [terminal_effect_score L.ideal P n b pi,terminal_effect_score B P n b p]
        exact (L.toOpeningCode.local_error P n b p).trans (cost t c))
      (P.rounds n) 0 [] B.control L.initial
    have initial := (OwfCommit.V19InverterGateError.effect_gap L.initial B.initial Z.op Z.pos Z.comp).trans L.initialClose
    exact (abs_sub_le _ (Z.trace L.initial.density) _).trans (add_le_add atSameInput initial)
  rw [score_effect,score_effect,← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ tape, (μ tape).toReal * R := by
      apply Finset.sum_le_sum
      intro tape _
      rw [abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left (each tape) ENNReal.toReal_nonneg
    _ = R := by
      rw [← Finset.sum_mul,← ENNReal.toReal_sum (fun tape _ => μ.apply_ne_top tape),
        ← tsum_fintype (L := SummationFilter.unconditional (Bits (P.receiverCoins n))),μ.tsum_coe,ENNReal.toReal_one,one_mul]

end SenderCode
end Opening

section Registration

open NativeSenderOpening ArgumentReduction Filter V19PublicModelAsymptotic
open private OwfCommit.V19NPPrecisionSoundness.gap_error_of_scores OwfCommit.V19NPPrecisionSoundness.absorb_two
  from V19NPPrecisionSoundness

variable {K : ReductionModel} {R : Relation} {d : ℕ → ℕ} {F : NativeTargetHash.Family}
  (D : WitnessPreservingReduction K R) (U : Family R)
  (gens : U.Program → ℕ → V19NPGenerator.Generator R)
  (lengths : ∀ A, ∃ C k : ℕ, ∀ n, (gens A n).width ≤ C * (n+1)^k)
  (J : Interpreter) (key : V19Grid.KeyWire F) (f : FunctionFamily d)

local notation "P" => V19PublicTheorem.protocol key f
local notation "live" => V19UniformPublicStop.live key f P

/-- The primitive error budget includes initialization, the local send
instruments, the opening channel and the measured readout. -/
structure Compilation where
  widths : ∀ A n, V19NPEncodedProgram.Widths (U.Control A n)
  workspace : ∀ A n, V19NPBinarySender.Workspace U gens A n
  program : U.Program → ℕ → J.Program
  bounds : ∀ A, ∀ᶠ n in atTop, V19NPEncodedProgram.Bounds U D gens key f A n (widths A n)
  reached : ∀ A, ∀ᶠ n in atTop, V19NPBinarySender.ReachedFits U D gens lengths key f A n
    (widths A n) (workspace A n)
  operations : ∀ A precision, ∀ᶠ n in atTop,
    ∃ (code : SenderCode (J.circuit P (program A precision) n)) (openingBudget : ℝ),
      Nonempty (V19NativeSenderEncoding.Encoding
        (V19NPBinarySender.circuit U D gens lengths key f A n (widths A n) (workspace A n)) code.ideal) ∧
      0 ≤ openingBudget ∧ (∀ t c, (code.prepare t c).error + code.readError ≤ openingBudget) ∧
      ((P).rounds n : ℝ)* code.sendError + openingBudget + code.initialError ≤ inversePower n precision

theorem Compilation.signed_error (L : Compilation D U gens lengths J key f) (A : U.Program) (p : ℕ) :
    ∀ᶠ n in atTop, |V19NPStreamReduction.expectedGap D U gens lengths key f A n -
      (test (J.circuit P (L.program A p) n) P n (live n)).signedGap P n| ≤ 2 * inversePower n p := by
  filter_upwards [L.bounds A,L.reached A,L.operations A p] with n widths fits operations
  obtain ⟨code,openingBudget,⟨encoded⟩,nonneg,localCosts,budget⟩ := operations
  have actual := V19NPBinarySender.gap U D gens lengths key f A n _ _ widths fits
  rw [← actual,← encoded.gap P n (live n)]
  exact OwfCommit.V19NPPrecisionSoundness.gap_error_of_scores P n _ _ _
    (fun b => (code.score_error P n (live n) openingBudget nonneg localCosts b).trans budget)

def Compilation.realization (L : Compilation D U gens lengths J key f) :
    V19NPPrecisionSoundness.Realization D U gens lengths J key f := by
  apply V19NPStreamReduction.realization D U gens lengths key f J (fun A t => L.program A (t+1))
  intro A t
  filter_upwards [L.signed_error D U gens lengths J key f A (t+1),eventually_ge_atTop 1] with n error hn
  have small := error.trans (OwfCommit.V19NPPrecisionSoundness.absorb_two hn (k := t))
  let x := V19NPStreamReduction.expectedGap D U gens lengths key f A n
  let y := (test (J.circuit P (L.program A (t+1)) n) P n (live n)).signedGap P n
  have triangle : |x| ≤ |x-y| + |y| := by simpa only [sub_zero] using abs_sub_le x y 0
  change |x-y| ≤ inversePower n t at small
  exact triangle.trans (by change |x-y| + |y| ≤ |y| + inversePower n t; linarith only [small])

end Registration

end
end OwfCommit.V19NPApproximatePrefix
