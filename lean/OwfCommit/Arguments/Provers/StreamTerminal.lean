import OwfCommit.Arguments.Provers.StreamRounds
import OwfCommit.Arguments.Provers.AdaptiveFinish
import OwfCommit.Arguments.Provers.PathMean

/-! A measured terminal program selects an opening preparation by its
classical report and applies it on the surviving quantum register. -/
namespace OwfCommit.NPStreamTerminal

open ClassicalInteraction Matrix ProverInstruments NativeSenderOpening SourceStopExecution
open HeavyParentInstrument NPOpeningAttack NPAdaptiveFinish
open scoped Classical
noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {d e : ℕ}

/-- Apply the opening operation on the selected native posterior. An
abort contributes zero opening density. -/
def payoff (next : X → Preparation d e) (out : Option X × State d) : Operator e :=
  out.1.elim 0 (fun x => (next x).apply out.2.density)

/-- The rectangular terminal operation, including all measured Kraus
paths. The reported label selects the next Kraus family. -/
def compose (Q : Program (Option X) d) (next : X → Preparation d e) : Preparation d e :=
  afterInstrument Q.instrument (fun a => (Q.report a).map next)

theorem compose_apply (Q : Program (Option X) d) (next : X → Preparation d e) (ρ : Operator d) :
    (compose Q next).apply ρ = ∑ a, (chosen ((Q.report a).map next)).apply
      (SourceRootReadout.branchOperator Q.instrument a ρ) :=
  afterInstrument_apply Q.instrument (fun a => (Q.report a).map next) ρ

/-- The unconditional prepared density is the expectation under the
actual joint law of the report and its conditional state. -/
theorem compose_law (Q : Program (Option X) d) (next : X → Preparation d e) (ρ : State d) :
    (compose Q next).apply ρ.density = NPPathMean.mean (Q.run ρ) (payoff next) := by
  rw [compose,afterInstrument_weighted,NPPathMean.mean,Program.run,PreKeyInstrument.measured,
    PMF.map_comp,expectation_map]
  apply Finset.sum_congr rfl
  intro a _
  cases report : Q.report a with
  | none => simp [payoff,Function.comp_apply,report]
  | some x => simp [payoff,Function.comp_apply,report,chosen]

/-- A classical output projector can be applied to each continuation
or to the composed terminal preparation, with the same matrix action. -/
theorem compose_restrict (Q : Program (Option X) d) (next : X → Preparation d e)
    (keep : Fin e → Prop) [DecidablePred keep] (ρ : Operator d) :
    ((compose Q next).restrict keep).apply ρ = (compose Q (fun x => (next x).restrict keep)).apply ρ := by
  ext i j : 1
  rw [Preparation.restrict_entry,compose_apply,compose_apply,Matrix.sum_apply,Matrix.sum_apply]
  by_cases inside : keep i ∧ keep j
  · rw [ite_eq_left inside]
    apply Finset.sum_congr rfl
    intro a _
    cases Q.report a with
    | none => rfl
    | some x => simp [chosen,Preparation.restrict_entry,inside]
  · rw [ite_eq_right inside]
    symm
    apply Finset.sum_eq_zero
    intro a _
    cases Q.report a with
    | none => simp
    | some x => simp [chosen,Preparation.restrict_entry,inside]

section Installed

variable (C : Circuit) (S : OpeningTest)
  (program : Transcript → C.Control → Program (Option X) C.memory)
  (next : Transcript → C.Control → X → Preparation C.memory S.dim)

/-- Select the terminal measured program from the actual public record
and native controller. -/
def finish (t : Transcript) (c : C.Control) : Preparation C.memory S.dim :=
  compose (program t c) (next t c)

def circuit : Circuit := install C S (finish C S program next)

def guardedCircuit : Circuit := install C S (restrictToTranscript C S (finish C S program next))

variable (P : BitProtocol) (n : ℕ) (live : Transcript → Bool)

def value (o : Option (Position C P n)) : Operator S.dim :=
  o.elim 0 (fun p => NPPathMean.mean ((program p.transcript p.control).run p.state)
    (payoff (next p.transcript p.control)))

theorem branchDensity_law (o : Option (Position C P n)) :
    branchDensity C S (finish C S program next) P n o = value C S program next P n o := by
  rcases o with _ | p
  · rfl
  · exact compose_law (program p.transcript p.control) (next p.transcript p.control) p.state

/-- Native prechallenge density is the nested expectation over the
actual wire history and the terminal measured program at that history. -/
theorem preparedDensity_law :
    preparedDensity C S (finish C S program next) P n live =
      NPPathMean.mean (run C P n live) (value C S program next P n) := by
  rw [NPPathMean.enumerated _ (index C P n live)]
  unfold preparedDensity
  apply Finset.sum_congr rfl
  intro a _
  rw [branchDensity_law]
  rfl

/-- Project each live terminal result to the labels matching the external
transcript reached by its sender. -/
def guardedNext (t : Transcript) (c : C.Control) (x : X) : Preparation C.memory S.dim :=
  (next t c x).restrict (fun i => S.transcript i = t)

theorem guardedPreparedDensity_law :
    preparedDensity C S (restrictToTranscript C S (finish C S program next)) P n live =
      NPPathMean.mean (run C P n live) (value C S program (guardedNext C S next) P n) := by
  rw [← preparedDensity_law]
  unfold preparedDensity
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  rcases (index C P n live a).val with _ | p
  · rfl
  · exact compose_restrict _ _ _ _

end Installed
end
end OwfCommit.NPStreamTerminal
