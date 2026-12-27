import OwfCommit.Arguments.Provers.StreamRounds
import OwfCommit.Arguments.Provers.MixedCommit

/-! Run a measured initialization before the first external send on the
same quantum register. Initialization produces only classical control.
The external receiver's tape is sampled once and is never passed to it. -/
namespace OwfCommit.NPStreamSender
open Matrix ClassicalInteraction ProverInstruments NativeSenderOpening HeavyParentInstrument
open NPStreamRounds PrefixExecution SourceStopExecution
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {C : Type} {d : ℕ}

private def label (Q : Program (Option (Message × C)) d) := Fintype.equivFin Q.Path

def asAction (Q : Program (Option (Message × C)) d) : Action C d where
  outcomes := Fintype.card Q.Path
  instrument :=
    { rank a := Q.instrument.rank ((label Q).symm a)
      kraus a k := Q.instrument.kraus ((label Q).symm a) k
      complete := ((label Q).symm.sum_comp (fun a => ∑ i, (Q.instrument.kraus a i)ᴴ * Q.instrument.kraus a i)).trans
        Q.instrument.complete }
  report a := Q.report ((label Q).symm a)

open private OwfCommit.NPMixedCommit.action_run_of_weighted from OwfCommit.Arguments.Provers.MixedCommit
open private OwfCommit.SourceInstrument.map_apply_injective from OwfCommit.Extraction.SourceInstrument

theorem asAction_run (Q : Program (Option (Message × C)) d) (ρ : State d) :
    (asAction Q).run ρ = (Q.run ρ).map (NPStreamRounds.read pair) := by
  let μ := (Quantum.law Q.instrument ρ).map (label Q)
  let σ := fun a => Quantum.posterior Q.instrument ρ ((label Q).symm a)
  have branch (a : Fin (Fintype.card Q.Path)) : (μ a).toReal • (σ a).density = (asAction Q).branch ρ a := by
    obtain ⟨x,rfl⟩ := (label Q).surjective a
    rw [show μ (label Q x) = Quantum.law Q.instrument ρ x from
      OwfCommit.SourceInstrument.map_apply_injective _ _ (label Q).injective x]
    let mass := fun a : Q.Path => ((Quantum.law Q.instrument ρ) x).toReal •
      (Quantum.posterior Q.instrument ρ a).density = SourceRootReadout.branchOperator Q.instrument a ρ.density
    exact (congrArg mass ((label Q).symm_apply_apply x)).mpr (Quantum.posterior_weight Q.instrument ρ x)
  rw [OwfCommit.NPMixedCommit.action_run_of_weighted (asAction Q) ρ μ σ branch]
  simp only [μ,Program.run,PreKeyInstrument.measured,PMF.map_comp]
  apply congrArg (PMF.map · _)
  funext x
  simp only [Function.comp_apply,asAction,σ,Equiv.symm_apply_apply,NPStreamRounds.read]
  cases Q.report x <;> rfl

variable (boot : Program (Option C) d) (σ : State d) (send : ℕ → Transcript → C → Action C d)

def localSender (c : C) : Circuit where
  memory := d
  output := d
  Control := C
  control := c
  initial := σ
  send := send
  prepare _ _ := ⟨1,fun _ => 1,by simp⟩
  bit _ _ _ := false
  witness _ _ _ := []
  distinguish _ _ := InstrumentComposition.sample (PMF.pure false) d

private def mark : Option (Message × C) → Option (Message × Option C) := Option.map (fun (w,c) => (w,some c))

private def act (j : ℕ) (t : Transcript) (c : C) := relabel (Program.send (send j t c)) mark

def circuit : Circuit where
  memory := d
  output := d
  Control := Option C
  control := none
  initial := σ
  send j t opt := asAction (opt.elim (bindLive boot (act send j t)) (act send j t))
  prepare _ _ := ⟨1,fun _ => 1,by simp⟩
  bit _ _ _ := false
  witness _ _ _ := []
  distinguish _ _ := InstrumentComposition.sample (PMF.pure false) d

local notation "B" => circuit boot σ send

private def tagged : Option (Message × C × State d) → Option (Message × Option C × State d) :=
  Option.map fun (w,c,ρ) => (w,some c,ρ)

private theorem act_law (j : ℕ) (t : Transcript) (c : C) (ρ : State d) :
    ((act send j t c).run ρ).map (NPStreamRounds.read pair) = ((send j t c).run ρ).map tagged := by
  rw [act,relabel_run,← Program.run_send _ _,PMF.map_comp,PMF.map_comp]
  apply congrArg (PMF.map · _)
  funext ⟨o,τ⟩
  cases o <;> rfl

theorem firstSend (j : ℕ) (t : Transcript) :
    (((B).send j t none).run σ) = (boot.run σ).bind fun (o,ρ) =>
      o.elim (PMF.pure none) (fun c => ((send j t c).run ρ).map tagged) := by
  change (asAction (bindLive boot (act send j t))).run σ = _
  rw [asAction_run,bindLive,Program.run_continueWith,PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext ⟨o,ρ⟩
  cases o with
  | none => simp [PMF.pure_map,NPStreamRounds.read]
  | some c => exact act_law ..

theorem laterSend (j : ℕ) (t : Transcript) (c : C) (ρ : State d) :
    (((B).send j t (some c)).run ρ) = ((send j t c).run ρ).map tagged := by
  change (asAction (act send j t c)).run ρ = _
  rw [asAction_run,act_law]

variable (P : BitProtocol) (n : ℕ) (live : Transcript → Bool)

def position (c : C) (ρ : State d) (p : Position (localSender ρ send c) P n) : Position B P n :=
  ⟨p.tape,p.transcript,some p.control,p.state⟩

private theorem step_first (tape : Bits (P.receiverCoins n)) :
    (process B P n live).step 0 (start B P n tape) =
      (boot.run σ).bind fun (o,ρ) => o.elim (PMF.pure none) (fun c =>
        ((process (localSender ρ send c) P n live).step 0 (start _ P n tape)).map
          (Option.map (position boot σ send P n c ρ))) := by
  change ((((B).send 0 [] none).run σ).map _) = _
  rw [firstSend,PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext ⟨o,ρ⟩
  cases o with
  | none => exact PMF.pure_map _ _
  | some c =>
    change (((send 0 [] c).run ρ).map tagged).map _ = (((send 0 [] c).run ρ).map _).map _
    rw [PMF.map_comp,PMF.map_comp]
    apply congrArg (PMF.map · _)
    funext out
    rcases out with _ | ⟨w,c',τ⟩
    · rfl
    · simp [tagged,Function.comp_apply,reply,start,exchange,position,apply_ite]

private theorem step_later (j : ℕ) (c : C) (ρ : State d) (p : Position (localSender ρ send c) P n) :
    (process B P n live).step j (position boot σ send P n c ρ p) =
      ((process (localSender ρ send c) P n live).step j p).map (Option.map (position boot σ send P n c ρ)) := by
  change ((((B).send j p.transcript (some p.control)).run p.state).map _) =
    (((send j p.transcript p.control).run p.state).map _).map _
  rw [laterSend,PMF.map_comp,PMF.map_comp]
  apply congrArg (PMF.map · _)
  funext out
  rcases out with _ | ⟨w,c',τ⟩
  · rfl
  · simp [tagged,Function.comp_apply,reply,exchange,position,apply_ite]

private def localRun (k : ℕ) (o : Option C × State d) : PMF (Option (Position B P n)) :=
  o.1.elim (PMF.pure none) (fun c => ((process (localSender o.2 send c) P n live).run k).map
    (Option.map (position boot σ send P n c o.2)))

theorem run_succ (k : ℕ) :
    (process B P n live).run (k+1) = (boot.run σ).bind (localRun boot σ send P n live (k+1)) := by
  induction k with
  | zero =>
    simp only [Process.run,process,PMF.map_comp,PMF.bind_map]
    change (PMF.uniformOfFintype (Bits (P.receiverCoins n))).bind
      (fun r => (process B P n live).step 0 (start B P n r)) = _
    simp_rw [step_first]
    rw [PMF.bind_comm]
    apply congrArg (PMF.bind _)
    funext ⟨o,ρ⟩
    cases o with
    | none => exact PMF.bind_const _ _
    | some c => simp only [localRun,Option.elim_some,Process.run,process,PMF.map_comp,PMF.bind_map,
        PMF.map_bind,Function.comp_apply,Process.advance]
  | succ k ih =>
    rw [Process.run,ih,PMF.bind_bind]
    apply congrArg (PMF.bind _)
    funext ⟨o,ρ⟩
    cases o with
    | none => exact PMF.pure_bind _ _
    | some c =>
      change ((((process (localSender ρ send c) P n live).run (k+1)).map _).bind _) =
        ((((process (localSender ρ send c) P n live).run (k+1)).bind _).map _)
      rw [PMF.bind_map,PMF.map_bind]
      apply congrArg (PMF.bind _)
      funext p
      rcases p with _ | p
      · simp [Function.comp_apply,Process.advance,PMF.pure_map]
      · exact step_later ..

theorem run_eq (positive : 0 < P.rounds n) :
    run B P n live = (boot.run σ).bind (fun (o,ρ) => o.elim (PMF.pure none) (fun c =>
      (run (localSender ρ send c) P n live).map (Option.map (position boot σ send P n c ρ)))) := by
  obtain ⟨k,h⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
  simp only [run,h]
  exact run_succ boot σ send P n live k

end
end OwfCommit.NPStreamSender
