import OwfCommit.Circuits.Interactions.Continuation
import OwfCommit.Transcripts.Simulation.Full

/-!
# Public reply branches in the presence of an external log

The two reply alphabets need not have the same capacity. Test for the
same raw reply on both sides and use the resulting subnormalized
operator, including the reference. Monitoring then preserves each such
branch for every log input, even when the update merges old log values.
-/
namespace OwfCommit.CircuitContinuation.Watch

open ClassicalInteraction InstrumentComposition Matrix
open CircuitAlphabet (erase)
open CircuitModel (Interface)
open AdaptiveVerifierQuery
open TranscriptBridge (Update monitor monitor_branch attach sector attach_sum)
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 2300

open private OwfCommit.ActiveVerifier.pure_branch from OwfCommit.Arguments.Verifiers.ActiveVerifier
open private OwfCommit.CircuitContinuation.extendReply
  OwfCommit.CircuitContinuation.extend_zero
  OwfCommit.CircuitContinuation.extend_left
  OwfCommit.CircuitContinuation.extend_right from OwfCommit.Circuits.Interactions.ContinuationReply

variable {d r k : ℕ} {Ω : Type} [Fintype Ω] {m n : Finset Message}
  {A : Verifier} {B : Interface}

abbrev Packet (m : Finset Message) := Option (↥m)

theorem injective (m : Finset Message) : Function.Injective (erase (m := m)) := by
  rintro (_|a) (_|b) h
  · rfl
  · cases h
  · cases h
  · exact congrArg some (Subtype.ext (Option.some.inj h))

def branchAt (I : Instrument (Packet m) d) (x : Option Message) (ρ : JointOperator d r) :=
  ∑ a, if erase a = x then I.branch a ρ else 0

theorem branchAt_erase (I : Instrument (Packet m) d) (a : Packet m)
    (ρ : JointOperator d r) : branchAt I (erase a) ρ = I.branch a ρ := by
  simp [branchAt,(injective m).eq_iff]

theorem branchAt_match (H : Matches A B) (q : Query) (x : Option Message)
    (ρ : JointOperator q.round.d r) :
    branchAt (A.reply q) x ρ = branchAt ((B.retime q.round.size).reply q) x ρ := by
  have h := H.reply q
    (fun a => sample (PMF.pure (decide (erase a = x))) q.round.d)
    (fun b => sample (PMF.pure (decide (erase b = x))) q.round.d)
    true ρ (by intro a b he σ; rw [he])
  simpa [branchAt,thenBranch_branch,OwfCommit.ActiveVerifier.pure_branch] using h

/-- Project onto a public reply after installing the logger. The sum
runs over the old log indices with their respective input sectors. -/
theorem branchAt_monitor (δ : Option Message → Fin k → Fin k)
    (I : Instrument (Packet m) d) (x : Option Message) (ρ : JointOperator (d*k) r) :
    branchAt (monitor (fun a => δ (erase a)) I) x ρ =
      ∑ u : Fin k, attach (δ x u) (branchAt I x (sector u u ρ)) := by
  simp only [branchAt,monitor_branch,attach_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : erase a = x <;> simp [ha,attach]

private theorem sum_raw (I : Instrument (Packet m) d) (K : Packet m → Instrument Ω d)
    (z : Ω) (ρ : JointOperator d r)
    (U : Finset (Option Message)) (cover : Finset.univ.image (erase (m := m)) ⊆ U)
    (f : Option Message → JointOperator d r → JointOperator d r)
    (zero : ∀ x, f x 0 = 0)
    (next : ∀ a σ, f (erase a) σ = (K a).branch z σ) :
    (thenBranch I K).branch z ρ = ∑ x ∈ U, f x (branchAt I x ρ) := by
  rw [thenBranch_branch]
  calc
    _ = ∑ x ∈ Finset.univ.image (erase (m := m)), f x (branchAt I x ρ) := by
      rw [Finset.sum_image (injective m).injOn]
      simp only [branchAt_erase,next]
    _ = _ := by
      apply Finset.sum_subset cover
      intro x _ miss
      have no (a : Packet m) : erase a ≠ x :=
        fun e => miss (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,e⟩)
      simp [branchAt,no,zero]

theorem post_raw (I : Instrument (Packet m) d) (J : Instrument (Packet n) d)
    (K : Packet m → Instrument Ω d) (L : Packet n → Instrument Ω d)
    (z : Ω) (ρ : JointOperator d r)
    (same : ∀ x, branchAt I x ρ = branchAt J x ρ)
    (step : ∀ a b, erase a = erase b → ∀ σ : JointOperator d r,
      (K a).branch z σ = (L b).branch z σ) :
    (thenBranch I K).branch z ρ = (thenBranch J L).branch z ρ := by
  let U := Finset.univ.image (erase (m := m)) ∪ Finset.univ.image (erase (m := n))
  let f := OwfCommit.CircuitContinuation.extendReply (r := r) K L z
  have zero : ∀ x, f x 0 = 0 := OwfCommit.CircuitContinuation.extend_zero K L z
  rw [sum_raw I K z ρ U (Finset.subset_union_left) f zero
        (OwfCommit.CircuitContinuation.extend_left K L z),
      sum_raw J L z ρ U (Finset.subset_union_right) f zero
        (fun b σ => OwfCommit.CircuitContinuation.extend_right K L z b σ step)]
  simp only [same]

theorem reply (H : Matches A B) (δ : Update k) (q : Query) (i : ℕ) (w : Message)
    (I : A.Reply q → Instrument Ω (q.round.d*k))
    (K : CircuitAlphabet.Reply B q → Instrument Ω (q.round.d*k))
    (z : Ω) (ρ : JointOperator (q.round.d*k) r)
    (step : ∀ a b, erase a = erase b → ∀ σ : JointOperator (q.round.d*k) r,
      (I a).branch z σ = (K b).branch z σ) :
    (thenBranch (monitor (fun a => δ (.exchange i w (erase a))) (A.reply q)) I).branch z ρ =
    (thenBranch (monitor (fun a => δ (.exchange i w (erase a)))
      ((B.retime q.round.size).reply q)) K).branch z ρ := by
  refine post_raw _ _ _ _ _ _ ?_ step
  intro x
  let f := fun a => δ (.exchange i w a)
  rw [branchAt_monitor f,branchAt_monitor f]
  simp only [branchAt_match H]

end
end OwfCommit.CircuitContinuation.Watch
