import OwfCommit.Extraction.CHV.SetupBound
import OwfCommit.Binding.NativeSenderOpening

/-! A single native commit circuit can choose its initial private sender
inside a finite mixed register and retain that choice in its control. -/
namespace OwfCommit.NPMixedCommit

open ClassicalInteraction Matrix NativeSenderOpening PrefixExecution ProverInstruments
open CHVBlockwise
open scoped Classical ComplexOrder MatrixOrder ENNReal
noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open private OwfCommit.SourceInstrument.density_injective OwfCommit.SourceInstrument.map_apply_injective
  from OwfCommit.Extraction.SourceInstrument

section Blocks

variable {ι : Type} [Fintype ι] {d : ι → ℕ}

abbrev dimension (d : ι → ℕ) := Fintype.card (Σ i, Fin (d i))

def layout (d : ι → ℕ) : Fin (dimension d) ≃ Σ i, Fin (d i) := (Fintype.equivFin _).symm

private def single (i : ι) (M : Operator (d i)) (t : ι) : Operator (d t) :=
  if same : i = t then same ▸ M else 0

omit [Fintype ι] in
@[simp] private theorem single_same (i : ι) (M : Operator (d i)) : single i M i = M := by simp [single]

omit [Fintype ι] in
private theorem single_other {i t : ι} (different : i ≠ t) (M : Operator (d i)) :
    single i M t = 0 := by simp [single,different]

omit [Fintype ι] in
private theorem single_smul (a : ℝ) (i : ι) (M : Operator (d i)) :
    single i (a • M) = fun t => a • single i M t := by
  funext t
  by_cases h : i = t
  · subst t
    simp
  · simp [single_other h]

def insert (i : ι) (σ : State (d i)) : State (dimension d) where
  density := join (layout d) (single i σ.density)
  positive := join_psd _ _ fun t => by
    by_cases h : i = t
    · subst t
      simpa only [single_same] using σ.positive
    · rw [single_other h]
      exact Matrix.PosSemidef.zero
  normalized := by
    rw [CHVSetupBound.trace_join,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [single_same,σ.normalized]
    · intro t _ h
      rw [single_other h.symm,Matrix.trace_zero]

def mixState (μ : PMF ι) (σ : ∀ i, State (d i)) : State (dimension d) where
  density := join (layout d) (fun i => (μ i).toReal • (σ i).density)
  positive := join_psd _ _ fun i => (σ i).positive.smul ENNReal.toReal_nonneg
  normalized := by
    have mass : (∑ i, μ i) = 1 := by rw [← tsum_fintype (L := SummationFilter.unconditional ι),μ.tsum_coe]
    have total : ∑ i, (μ i).toReal = 1 := by
      rw [← ENNReal.toReal_sum (fun i _ => μ.apply_ne_top i),mass,ENNReal.toReal_one]
    rw [CHVSetupBound.trace_join]
    simp only [Matrix.trace_smul,State.normalized,Complex.real_smul,mul_one,← Complex.ofReal_sum,total,
      Complex.ofReal_one]

@[simp] theorem insert_sector (i : ι) (σ : State (d i)) :
    sector (layout d) (insert i σ).density i = σ.density := by
  ext x y : 1
  simp [sector,insert,join,Matrix.blockDiagonal'_apply_eq]

theorem mixState_pure (i : ι) (σ : ∀ i, State (d i)) :
    mixState (PMF.pure i) σ = insert i (σ i) := by
  apply OwfCommit.SourceInstrument.density_injective
  apply congrArg (join (layout d))
  funext t
  by_cases same : i = t
  · subst t
    simp
  · simp [PMF.pure_apply,single_other same,Ne.symm same]

variable {Ctrl : ι → Type} {C : Type}
  (actions : ∀ i, Action (Ctrl i) (d i)) (wrap : ∀ i, Ctrl i → C)

private abbrev Labels := Σ i, Fin (actions i).outcomes
private def index : Labels actions ≃ Fin (Fintype.card (Labels actions)) := Fintype.equivFin _

private def joinedInstrument : Instrument (Labels actions) (dimension d) where
  rank a := (actions a.1).instrument.rank a.2
  kraus a k := join (layout d) (single a.1 ((actions a.1).instrument.kraus a.2 k))
  complete := by
    simp_rw [← join_adjoint,← join_mul,← join_sum,← join_one (layout d)]
    apply congrArg (join (layout d))
    funext t
    rw [Fintype.sum_sigma,Finset.sum_eq_single_of_mem t (Finset.mem_univ _)]
    · simpa only [single_same] using (actions t).instrument.complete
    · intro i _ h
      simp [single_other h]

def joinedAction : Action C (dimension d) where
  outcomes := Fintype.card (Labels actions)
  instrument :=
    { rank a := (joinedInstrument actions).rank ((index actions).symm a)
      kraus a k := (joinedInstrument actions).kraus ((index actions).symm a) k
      complete := ((index actions).symm.sum_comp (fun a =>
        ∑ k, ((joinedInstrument actions).kraus a k)ᴴ * (joinedInstrument actions).kraus a k)).trans
        (joinedInstrument actions).complete }
  report a := let ⟨i,o⟩ := (index actions).symm a
    ((actions i).report o).map (fun (m,c) => (m,wrap i c))

private theorem joined_branch (μ : PMF ι) (σ : ∀ i, State (d i))
    (i : ι) (o : Fin (actions i).outcomes) :
    (joinedAction actions wrap).branch (mixState μ σ) (index actions ⟨i,o⟩) =
      join (layout d) (single i ((μ i).toReal • (actions i).branch (σ i) o)) := by
  let K := joinedInstrument actions
  let score (a : Labels actions) := ∑ k, K.kraus a k * (mixState μ σ).density * (K.kraus a k)ᴴ
  change score ((index actions).symm (index actions ⟨i,o⟩)) = _
  rw [(index actions).symm_apply_apply]
  dsimp only [score,K,joinedInstrument,mixState]
  simp_rw [← join_adjoint,← join_mul,← join_sum]
  apply congrArg (join (layout d))
  funext t
  by_cases h : i = t
  · subst t
    simp only [single_same,Matrix.mul_smul,Matrix.smul_mul,Action.branch,Finset.smul_sum]
  · simp [single_other h]

private theorem action_run_of_weighted {e : ℕ} (act : Action C e) (ρ : State e)
    (μ : PMF (Fin act.outcomes)) (next : Fin act.outcomes → State e)
    (h : ∀ a, (μ a).toReal • (next a).density = act.branch ρ a) :
    act.run ρ = μ.map fun a => (act.report a).map (fun (m,c) => (m,c,next a)) := by
  have mass : act.outcomeLaw ρ = μ := by
    ext a
    apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
    have equal := congrArg (fun (M : Operator e) => M.trace.re) ((act.weighted_posterior ρ a).trans (h a).symm)
    simpa [Matrix.trace_smul,State.normalized,Complex.real_smul] using equal
  ext o
  simp only [Action.run,mass,PMF.map_apply]
  apply tsum_congr
  intro a
  by_cases hz : μ a = 0
  · simp [hz]
  · have hn := (ENNReal.toReal_pos hz (μ.apply_ne_top a)).ne'
    have equal := (act.weighted_posterior ρ a).trans (h a).symm
    rw [mass] at equal
    have hit : act.posterior ρ a = next a := by
      apply OwfCommit.SourceInstrument.density_injective
      simpa only [smul_smul,inv_mul_cancel₀ hn,one_smul] using
        congrArg (fun M : Operator e => (μ a).toReal⁻¹ • M) equal
    rw [hit]

private def outcomeMix (μ : PMF ι) (σ : ∀ i, State (d i)) : PMF (Fin (Fintype.card (Labels actions))) :=
  μ.bind fun i => ((actions i).outcomeLaw (σ i)).map (fun o => index actions ⟨i,o⟩)

private theorem outcomeMix_at (μ : PMF ι) (σ : ∀ i, State (d i)) (i : ι) (o : Fin (actions i).outcomes) :
    outcomeMix actions μ σ (index actions ⟨i,o⟩) = μ i * (actions i).outcomeLaw (σ i) o := by
  rw [outcomeMix,PMF.bind_apply,tsum_eq_single i]
  · rw [OwfCommit.SourceInstrument.map_apply_injective _ _
      (fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp ((index actions).injective h)).2)]
  · intro j different
    rw [PMF.map_apply]
    have disjoint (p : Fin (actions j).outcomes) : index actions ⟨i,o⟩ ≠ index actions ⟨j,p⟩ :=
      fun equal => different (congrArg Sigma.fst ((index actions).injective equal)).symm
    simp [disjoint]

/-- The first instrument has the exact prior mass on each native branch
and gives its embedded conditional posterior. -/
theorem joinedAction_run (μ : PMF ι) (σ : ∀ i, State (d i)) :
    (joinedAction actions wrap).run (mixState μ σ) = μ.bind fun i =>
      ((actions i).run (σ i)).map (Option.map fun (m,c,state) => (m,wrap i c,insert i state)) := by
  let A := joinedAction actions wrap
  let post (a : Fin A.outcomes) := let ⟨i,o⟩ := (index actions).symm a
    insert i ((actions i).posterior (σ i) o)
  have positioned (i : ι) (o : Fin (actions i).outcomes) :
      post (index actions ⟨i,o⟩) = insert i ((actions i).posterior (σ i) o) :=
    congrArg (fun a : Labels actions => insert a.1 ((actions a.1).posterior (σ a.1) a.2))
      ((index actions).symm_apply_apply ⟨i,o⟩)
  have weighted (a : Fin A.outcomes) : (outcomeMix actions μ σ a).toReal • (post a).density =
      A.branch (mixState μ σ) a := by
    obtain ⟨⟨i,o⟩,rfl⟩ := (index actions).surjective a
    rw [positioned,outcomeMix_at,ENNReal.toReal_mul,joined_branch]
    change ((μ i).toReal * ((actions i).outcomeLaw (σ i) o).toReal) • join (layout d)
      (single i ((actions i).posterior (σ i) o).density) = _
    rw [mul_smul,← join_smul,← single_smul,(actions i).weighted_posterior,← join_smul,← single_smul]
  rw [action_run_of_weighted A _ (outcomeMix actions μ σ) post weighted,outcomeMix,PMF.map_bind]
  apply congrArg (PMF.bind μ)
  funext i
  rw [Action.run,PMF.map_comp,PMF.map_comp]
  apply congrArg (fun f => ((actions i).outcomeLaw (σ i)).map f)
  funext o
  let report (a : Labels actions) : Option (Message × C) :=
    ((actions a.1).report a.2).map (fun (m,c) => (m,wrap a.1 c))
  have label : A.report (index actions ⟨i,o⟩) = ((actions i).report o).map (fun (m,c) => (m,wrap i c)) :=
    congrArg report ((index actions).symm_apply_apply ⟨i,o⟩)
  simp only [Function.comp_apply,positioned,label]
  rcases (actions i).report o with _ | ⟨m,c⟩ <;> rfl

end Blocks

section Commit

variable {ι : Type} [Fintype ι] (branch : ι → Circuit) (prior : PMF ι)

local notation "Ctrl" => (Σ i, (branch i).Control)
local notation "mem" => (fun i => (branch i).memory)
local notation "init" => (fun i => (branch i).initial)

private def abortAction (C : Type) (d : ℕ) : Action C d where
  outcomes := 1
  instrument := InstrumentComposition.sample (PMF.pure (0 : Fin 1)) d
  report _ := none

private def localAction (j : ℕ) (t : Transcript) (choice : Option Ctrl) (i : ι) :
    Action (branch i).Control (branch i).memory :=
  match choice with
  | none => (branch i).send j t (branch i).control
  | some a => if same : a.1 = i then (branch i).send j t (same ▸ a.2) else abortAction _ _

private def wrap (i : ι) (c : (branch i).Control) : Option Ctrl := some ⟨i,c⟩

/-- Commit-only circuit. The initially unobserved sector is read by the
first send, then used as stable private control. The reached memory is
available to the opening stage. -/
def commitCircuit : Circuit where
  memory := dimension mem
  output := dimension mem
  Control := Option Ctrl
  control := none
  initial := mixState prior init
  send j t c := joinedAction (localAction branch j t c) (wrap branch)
  prepare _ _ := ⟨1,fun _ => 1,by simp⟩
  bit _ _ _ := false
  witness _ _ _ := []
  distinguish _ _ := InstrumentComposition.sample (PMF.pure false) _

theorem firstSend (j : ℕ) (t : Transcript) :
    (((commitCircuit branch prior).send j t none).run (commitCircuit branch prior).initial) =
      prior.bind fun i => (((branch i).send j t (branch i).control).run (branch i).initial).map
        (Option.map fun (m,c,σ) => (m,some ⟨i,c⟩,insert (d := mem) i σ)) := by
  exact joinedAction_run (localAction branch j t none) (wrap branch) prior init

theorem laterSend (j : ℕ) (t : Transcript) (i : ι) (c : (branch i).Control) (σ : State (branch i).memory) :
    (((commitCircuit branch prior).send j t (some ⟨i,c⟩)).run (insert (d := mem) i σ)) =
      (((branch i).send j t c).run σ).map (Option.map fun (m,c',post) => (m,some ⟨i,c'⟩,insert (d := mem) i post)) := by
  let s (h : ι) : State (mem h) := if same : i = h then same ▸ σ else (branch h).initial
  have chosen : s i = σ := by simp [s]
  have law := joinedAction_run (localAction branch j t (some ⟨i,c⟩)) (wrap branch) (PMF.pure i) s
  rw [mixState_pure,PMF.pure_bind,chosen] at law
  simpa [commitCircuit,localAction,wrap] using law

variable (P : BitProtocol) (n : ℕ) (live : Transcript → Bool)

/-- Lift a successfully reached local position into the same branch
block, leaving the public transcript and private receiver tape intact. -/
def position (i : ι) (p : Position (branch i) P n) : Position (commitCircuit branch prior) P n :=
  ⟨p.tape,p.transcript,some ⟨i,p.control⟩,insert (d := mem) i p.state⟩

private theorem step_first (j : ℕ) (tape : Bits (P.receiverCoins n)) :
    (process (commitCircuit branch prior) P n live).step j (start (commitCircuit branch prior) P n tape) =
      prior.bind fun i => ((process (branch i) P n live).step j (start (branch i) P n tape)).map
        (Option.map (position branch prior P n i)) := by
  change ((((commitCircuit branch prior).send j [] none).run (commitCircuit branch prior).initial).map
    (reply _ P n live (start (commitCircuit branch prior) P n tape))) = _
  rw [firstSend,PMF.map_bind]
  apply congrArg (PMF.bind prior)
  funext i
  let μ := (((branch i).send j [] (branch i).control).run (branch i).initial)
  change (μ.map _).map _ =
    (μ.map (reply (branch i) P n live (start (branch i) P n tape))).map (Option.map (position branch prior P n i))
  rw [PMF.map_comp,PMF.map_comp]
  apply congrArg (fun f => (((branch i).send j [] (branch i).control).run (branch i).initial).map f)
  funext out
  rcases out with _ | ⟨m,c,ρ⟩
  · rfl
  · simp [Function.comp_apply,reply,start,exchange,position,apply_ite]

private theorem step_later (j : ℕ) (i : ι) (p : Position (branch i) P n) :
    (process (commitCircuit branch prior) P n live).step j (position branch prior P n i p) =
      ((process (branch i) P n live).step j p).map (Option.map (position branch prior P n i)) := by
  change ((((commitCircuit branch prior).send j p.transcript (some ⟨i,p.control⟩)).run (insert (d := mem) i p.state)).map
    (reply _ P n live (position branch prior P n i p))) = _
  rw [laterSend]
  let μ := (((branch i).send j p.transcript p.control).run p.state)
  change (μ.map _).map _ = (μ.map (reply (branch i) P n live p)).map (Option.map (position branch prior P n i))
  rw [PMF.map_comp,PMF.map_comp]
  apply congrArg (fun f => (((branch i).send j p.transcript p.control).run p.state).map f)
  funext out
  rcases out with _ | ⟨m,c,ρ⟩
  · rfl
  · simp [Function.comp_apply,reply,exchange,position,apply_ite]

/-- After the first send the physical run has exactly the prior mixture
of native runs, including abort and the conditional private memory. -/
theorem process_succ (k : ℕ) :
    (process (commitCircuit branch prior) P n live).run (k+1) = prior.bind fun i =>
      ((process (branch i) P n live).run (k+1)).map (Option.map (position branch prior P n i)) := by
  induction k with
  | zero =>
    simp only [Process.run,process,PMF.map_comp,PMF.bind_map]
    change (PMF.uniformOfFintype (Bits (P.receiverCoins n))).bind
      (fun t => (process (commitCircuit branch prior) P n live).step 0 (start (commitCircuit branch prior) P n t)) = _
    simp_rw [step_first]
    rw [PMF.bind_comm]
    simp only [PMF.map_bind,process,Function.comp_apply,Process.advance]
  | succ k ih =>
    change (((process (commitCircuit branch prior) P n live).run (k+1)).bind
      ((process (commitCircuit branch prior) P n live).advance (k+1))) =
      prior.bind fun i => ((((process (branch i) P n live).run (k+1)).bind
        ((process (branch i) P n live).advance (k+1))).map (Option.map (position branch prior P n i)))
    rw [ih,PMF.bind_bind]
    apply congrArg (PMF.bind prior)
    funext i
    rw [PMF.map_bind,PMF.bind_map]
    apply congrArg (PMF.bind ((process (branch i) P n live).run (k+1)))
    funext p
    rcases p with _ | p
    · simp [Process.advance,PMF.pure_map]
    · exact step_later branch prior P n live (k+1) i p

theorem run_eq (positive : 0 < P.rounds n) :
    NativeSenderOpening.run (commitCircuit branch prior) P n live = prior.bind fun i =>
      (NativeSenderOpening.run (branch i) P n live).map (Option.map (position branch prior P n i)) := by
  obtain ⟨k,h⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
  simp_rw [NativeSenderOpening.run,h]
  exact process_succ branch prior P n live k

theorem observed {Out : Type} (positive : 0 < P.rounds n)
    (read : Option (Position (commitCircuit branch prior) P n) → Out) :
    (NativeSenderOpening.run (commitCircuit branch prior) P n live).map read = prior.bind fun i =>
      (NativeSenderOpening.run (branch i) P n live).map (read ∘ Option.map (position branch prior P n i)) := by
  rw [run_eq branch prior P n live positive,PMF.map_bind]
  simp only [PMF.map_comp]

end Commit

end
end OwfCommit.NPMixedCommit
