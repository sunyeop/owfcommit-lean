import OwfCommit.Arguments.Provers.LocalOpening
import OwfCommit.Arguments.Provers.MixedCommit
import OwfCommit.Recording.RecorderLinearReplay

/-!
# Changes of coordinates in the sender's opening experiment

Classical control, private memory, Kraus outcomes and output labels can all use
different encodings. Local identities for the instruments and readout relate the two
opening tests.
-/
namespace OwfCommit.NativeSenderEncoding
open Matrix ClassicalInteraction ProverInstruments NativeSenderOpening PrefixExecution SourceStopExecution
open NPLocalOpening
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open private OwfCommit.NPMixedCommit.action_run_of_weighted from OwfCommit.Arguments.Provers.MixedCommit
open private OwfCommit.SourceInstrument.map_apply_injective OwfCommit.SourceInstrument.density_injective from OwfCommit.Extraction.SourceInstrument

def state {d e : ℕ} (V : Matrix (Fin e) (Fin d) ℂ) (iso : Vᴴ * V = 1) (ρ : State d) : State e :=
  (RecorderLinearReplay.embedMemory V iso ⟨true,ρ⟩).state

local notation "push" => CHVBranchTransport.embed

structure ActionCode {C D : Type} {d e : ℕ} (V : Matrix (Fin e) (Fin d) ℂ)
    (iso : Vᴴ * V = 1) (tag : C → D) (a : Action C d) (b : Action D e) where
  outcome : Fin a.outcomes ≃ Fin b.outcomes
  report : ∀ i, b.report (outcome i) = (a.report i).map (fun (w,c) => (w,tag c))
  branch : ∀ ρ i, b.branch (state V iso ρ) (outcome i) = push V (a.branch ρ i)

/-- One may check the linear map of each Kraus instruction on the
encoded input space, with independent numbering of outcomes and Kraus indices. -/
def ActionCode.ofKraus {C D : Type} {d e : ℕ} {V : Matrix (Fin e) (Fin d) ℂ}
    {iso : Vᴴ * V = 1} {tag : C → D} {a : Action C d} {b : Action D e}
    (outcome : Fin a.outcomes ≃ Fin b.outcomes)
    (report : ∀ i, b.report (outcome i) = (a.report i).map (fun (w,c) => (w,tag c)))
    (rank : ∀ i, Fin (a.instrument.rank i) ≃ Fin (b.instrument.rank (outcome i)))
    (gate : ∀ i j, b.instrument.kraus (outcome i) (rank i j) * V = V * a.instrument.kraus i j) :
    ActionCode V iso tag a b where
  outcome := outcome
  report := report
  branch ρ i := by
    change (∑ j, push (b.instrument.kraus (outcome i) j) (push V ρ.density)) =
      push V (∑ j, push (a.instrument.kraus i j) ρ.density)
    rw [← (rank i).sum_comp,CHVBranchTransport.embed_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [CHVBranchTransport.embed_embed,CHVBranchTransport.embed_embed,gate]

/-- The same gate-by-gate check applies to the rectangular opening channel. -/
theorem prepare_of_kraus {d e f g : ℕ} (A : OutputChannel.Channel d e) (B : OutputChannel.Channel f g)
    (V : Matrix (Fin f) (Fin d) ℂ) (F : Matrix (Fin g) (Fin e) ℂ)
    (rank : Fin A.rank ≃ Fin B.rank) (gate : ∀ i, B.kraus (rank i) * V = F * A.kraus i)
    (ρ : Operator d) : B.apply (push V ρ) = push F (A.apply ρ) := by
  change (∑ i, push (B.kraus i) (push V ρ)) = push F (∑ i, push (A.kraus i) ρ)
  rw [← rank.sum_comp,CHVBranchTransport.embed_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [CHVBranchTransport.embed_embed,CHVBranchTransport.embed_embed,gate]

theorem ActionCode.run {C D : Type} {d e : ℕ} {V : Matrix (Fin e) (Fin d) ℂ}
    {iso : Vᴴ * V = 1} {tag : C → D} {a : Action C d} {b : Action D e}
    (H : ActionCode V iso tag a b) (ρ : State d) :
    b.run (state V iso ρ) = (a.run ρ).map (Option.map fun (w,c,σ) => (w,tag c,state V iso σ)) := by
  let μ := (a.outcomeLaw ρ).map H.outcome
  let σ (j : Fin b.outcomes) := state V iso (a.posterior ρ (H.outcome.symm j))
  have calibrated (j : Fin b.outcomes) : (μ j).toReal • (σ j).density = b.branch (state V iso ρ) j := by
    obtain ⟨i,rfl⟩ := H.outcome.surjective j
    rw [H.branch,show μ (H.outcome i) = a.outcomeLaw ρ i from
      OwfCommit.SourceInstrument.map_apply_injective _ _ H.outcome.injective i,
      ← a.weighted_posterior ρ i]
    simp only [σ,Equiv.symm_apply_apply,state,RecorderLinearReplay.embedMemory,CHVBranchTransport.embed,
      Matrix.mul_smul,Matrix.smul_mul]
  rw [OwfCommit.NPMixedCommit.action_run_of_weighted b _ μ σ calibrated,Action.run,PMF.map_comp]
  rw [PMF.map_comp]
  apply congrArg (PMF.map · _)
  funext i
  simp only [Function.comp_apply,H.report,σ,Equiv.symm_apply_apply]
  cases a.report i <;> rfl

/-- The send, preparation, opening labels and final measured effect are
checked separately on the compiled registers. -/
structure Encoding (C B : Circuit) where
  memory : Matrix (Fin B.memory) (Fin C.memory) ℂ
  isometry : memoryᴴ * memory = 1
  control : C.Control → B.Control
  output : Fin C.output ↪ Fin B.output
  initial : B.initial = state memory isometry C.initial
  start : B.control = control C.control
  send : ∀ j t c, ActionCode memory isometry control (C.send j t c) (B.send j t (control c))
  prepare : ∀ t c ρ, (B.prepare t (control c)).apply (state memory isometry ρ).density =
    push (ProverResponseLaw.insert output) ((C.prepare t c).apply ρ.density)
  bit : ∀ t c i, B.bit t (control c) (output i) = C.bit t c i
  witness : ∀ t c i, B.witness t (control c) (output i) = C.witness t c i
  read : ∀ t c, readEffect (B.distinguish t (control c)) true * ProverResponseLaw.insert output =
    ProverResponseLaw.insert output * readEffect (C.distinguish t c) true

private theorem identity_state {d : ℕ} (ρ : State d) :
    state (1 : Operator d) (by simp) ρ = ρ := by
  apply OwfCommit.SourceInstrument.density_injective
  simp [state,RecorderLinearReplay.embedMemory]

private theorem identity_output (d : ℕ) : ProverResponseLaw.insert (Function.Embedding.refl (Fin d)) = 1 := by
  ext i j : 1
  simp [ProverResponseLaw.insert,Matrix.one_apply]

/-- The identity encoding for a circuit in its original coordinates. -/
def Encoding.refl (C : Circuit) : Encoding C C where
  memory := 1
  isometry := by simp
  control := id
  output := Function.Embedding.refl _
  initial := (identity_state _).symm
  start := rfl
  send j t c := ActionCode.ofKraus (Equiv.refl _) (fun i => by
    change (C.send j t c).report i = ((C.send j t c).report i).map _
    cases (C.send j t c).report i with
    | none => rfl
    | some pair => rcases pair with ⟨w,x⟩; rfl)
    (fun _ => Equiv.refl _) (fun _ _ => by simp)
  prepare t c ρ := by simp [identity_state,identity_output,CHVBranchTransport.embed]
  bit _ _ _ := rfl
  witness _ _ _ := rfl
  read _ _ := by simp [identity_output]

namespace Encoding
variable {C B : Circuit} (H : Encoding C B) (P : BitProtocol) (n : ℕ) (live : Transcript → Bool)

def position (p : Position C P n) : Position B P n :=
  ⟨p.tape,p.transcript,H.control p.control,state H.memory H.isometry p.state⟩

private theorem step (j : ℕ) (p : Position C P n) :
    (process B P n live).step j (H.position P n p) =
      ((process C P n live).step j p).map (Option.map (H.position P n)) := by
  change (((B.send j p.transcript (H.control p.control)).run (state H.memory H.isometry p.state)).map _) = _
  rw [(H.send j p.transcript p.control).run,PMF.map_comp]
  change _ = (((C.send j p.transcript p.control).run p.state).map _).map _
  rw [PMF.map_comp]
  apply congrArg (PMF.map · _)
  funext out
  rcases out with _ | ⟨w,c,ρ⟩
  · rfl
  · simp [position,Function.comp_apply,reply,exchange,apply_ite]

theorem run (k : ℕ) : (process B P n live).run k =
    ((process C P n live).run k).map (Option.map (H.position P n)) := by
  induction k with
  | zero =>
    simp only [Process.run,process,PMF.map_comp]
    apply congrArg (PMF.map · _)
    funext tape
    simp [NativeSenderOpening.start,position,H.initial,H.start,Function.comp_apply]
  | succ k ih =>
    rw [Process.run,Process.run,ih,PMF.bind_map,PMF.map_bind]
    apply congrArg (PMF.bind _)
    funext o
    rcases o with _ | p
    · simp [Function.comp_apply,Process.advance,PMF.pure_map]
    · exact H.step P n live k p

private theorem local_score (p : Position C P n) (b : Bool) :
    OpeningMixture.score (localTest B P n (H.position P n p)) P n b =
      OpeningMixture.score (localTest C P n p) P n b := by
  rw [← openingTest_score,← openingTest_score]
  let t := p.transcript
  let c := p.control
  change armScore (readEffect (B.distinguish t (H.control c)) true)
    (fun i => P.verify n t (B.bit t (H.control c) i) (B.witness t (H.control c) i))
    (B.bit t (H.control c)) b ((B.prepare t (H.control c)).apply (state H.memory H.isometry p.state).density) = _
  rw [H.prepare]
  apply armScore_push H.output _ _ (H.read t c) _ _ _ _ _ (H.bit t c)
  intro i
  simp [H.bit,H.witness,localTest,t,c]

include H in
theorem score (b : Bool) : OpeningMixture.score (test B P n live) P n b =
    OpeningMixture.score (test C P n live) P n b := by
  rw [NativeSenderOpening.score_test,NativeSenderOpening.score_test]
  change MarkedMass.mean (NativeSenderOpening.run B P n live) (index B P n live) (fun o => OpeningMixture.score (endTest B P n o) P n b) =
    MarkedMass.mean (NativeSenderOpening.run C P n live) (index C P n live) (fun o => OpeningMixture.score (endTest C P n o) P n b)
  rw [MarkedMass.mean_map _ (index C P n live) _ (H.run P n live (P.rounds n))]
  apply congrArg (MarkedMass.mean _ _)
  funext o
  rcases o with _ | p
  · rfl
  · exact H.local_score P n p b

include H in
theorem gap : (test B P n live).signedGap P n = (test C P n live).signedGap P n := by
  change OpeningMixture.score _ _ _ false - OpeningMixture.score _ _ _ true = _
  rw [H.score P n live false,H.score P n live true]
  rfl

end Encoding
end
end OwfCommit.NativeSenderEncoding
