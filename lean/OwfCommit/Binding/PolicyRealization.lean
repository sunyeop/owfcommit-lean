import OwfCommit.Commitment.ReceiverSimulation
import OwfCommit.Quantum.InstrumentComposition

/-!
# Realizing classical reply policies as quantum receivers

One-dimensional registers suffice to reproduce a policy's transcript probabilities, including
aborts. This gives the converse needed to equate the classical transcript bound with the
quantum trace distance bound.
-/
namespace OwfCommit.ClassicalInteraction

open Matrix
open scoped ComplexOrder ENNReal
noncomputable section

variable {messages : Finset Message} (Q : ReplyPolicy messages)

def ReplyPolicy.law (t : Transcript) (m : Message) : PMF (Option (↥messages)) :=
  PMF.ofFintype (fun o => ENNReal.ofReal (Q.transition t m o)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun o _ => Q.nonneg t m o), Q.total, ENNReal.ofReal_one])

theorem ReplyPolicy.law_real (t : Transcript) (m : Message) (o : Option (↥messages)) :
    (Q.law t m o).toReal = Q.transition t m o :=
  ENNReal.toReal_ofReal (Q.nonneg t m o)

/-- A receiver with one-dimensional quantum registers samples the policy's
    next classical reply, including its public abort outcome. -/
abbrev ReplyPolicy.receiver : QuantumReceiver where
  privateDim := 1
  referenceDim := 1
  messages := messages
  initial := 1
  initial_pos := Matrix.PosSemidef.one
  initial_trace := by simp
  step t m := InstrumentComposition.sample (Q.law t m) 1

theorem ReplyPolicy.runBranch (k : ℕ) (t : Transcript) (u : PublicTrace (↥messages) k)
    (ρ : JointOperator 1 1) :
    Q.receiver.runBranch k t u ρ = Q.likelihood k t u • ρ := by
  induction k generalizing t ρ with
  | zero => cases u; simp [QuantumReceiver.runBranch, ReplyPolicy.likelihood]
  | succ k ih =>
    change Message × Option (↥messages × PublicTrace (↥messages) k) at u
    rcases u with ⟨m,_ | ⟨reply,rest⟩⟩
    · change (InstrumentComposition.sample (Q.law t m) 1).branch none ρ = _ • ρ
      rw [InstrumentComposition.sample_branch,Q.law_real]
      rfl
    · change Q.receiver.runBranch k _ rest
        ((InstrumentComposition.sample (Q.law t m) 1).branch (some reply) ρ) = _ • ρ
      rw [InstrumentComposition.sample_branch,Q.law_real,ih,smul_smul]
      rw [mul_comm]
      rfl

theorem ReplyPolicy.probability (P : BitProtocol) (n : ℕ) (b : Bool) (u : Label P n Q.receiver) :
    probability P Q.receiver n b u = transcriptMass P n messages Q b u.val := by
  rw [probability_eq_weight_trace,Q.runBranch, Matrix.trace_smul,Q.receiver.initial_trace]
  simp only [Complex.real_smul, mul_one, Complex.ofReal_re]
  rfl

theorem ReplyPolicy.mass_off_support (P : BitProtocol) (n : ℕ) (b : Bool)
    (u : PublicTrace (↥messages) (P.rounds n)) (hu : u ∉ terminalLabels P n Q.receiver) :
    transcriptMass P n messages Q b u = 0 := by
  classical
  have noTape (s : Bits (P.senderCoins n)) : ¬ followsMessages P messages n b s (P.rounds n) [] u := by
    intro h
    have he := (followsSender_iff_replay P Q.receiver n b s _ [] u).mp h
    exact hu (he ▸ (replayLabel P Q.receiver n b s u.path).property)
  simp [transcriptMass, noTape]

/-- At each length the classical transcript criterion equals the trace-distance
    criterion for arbitrary finite-dimensional receivers and reference states. -/
theorem classicalTranscriptBound_iff_quantum (P : BitProtocol) (n : ℕ) (ε : ℝ≥0∞) :
    ClassicalTranscriptBound P n ε ↔ ∀ R : QuantumReceiver, (views P n R).traceDistance ≤ ε := by
  classical
  refine ⟨quantumView_le_of_classical P n, ?_⟩
  intro bound messages Q U
  let support := terminalLabels P n Q.receiver
  let f (u : PublicTrace (↥messages) (P.rounds n)) :=
    |transcriptMass P n messages Q false u - transcriptMass P n messages Q true u|
  have hz (u) (hu : u ∉ support) : f u = 0 := by
    simp [f,Q.mass_off_support P n _ u hu]
  have source : ∑ u ∈ U, f u ≤ ∑ u ∈ support, f u := by
    calc
      _ = ∑ u ∈ U ∩ support, f u := by
        symm
        exact Finset.sum_subset Finset.inter_subset_left (fun u hU hu =>
          hz u (fun hs => hu (Finset.mem_inter.mpr ⟨hU,hs⟩)))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ => abs_nonneg _)
  have hs := bound Q.receiver
  rw [traceDistance_views] at hs
  simp only [Q.probability] at hs
  have lift (S : Finset (PublicTrace (↥messages) (P.rounds n))) :
      ∑ u : ↥S, f u.val = ∑ u ∈ S, f u := Finset.sum_attach S f
  apply le_trans _ hs
  apply ENNReal.ofReal_le_ofReal
  change (∑ u : ↥U, f u.val) / 2 ≤ (∑ u : ↥support, f u.val) / 2
  rw [lift U,lift support]
  exact div_le_div_of_nonneg_right source (by norm_num)

end
end OwfCommit.ClassicalInteraction
