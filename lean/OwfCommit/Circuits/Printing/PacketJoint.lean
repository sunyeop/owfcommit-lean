import OwfCommit.Circuits.Printing.Packet

/-!
# Physical packets under an arbitrary reference and continuation

The native work value and the source action outcome correspond by a
bijection. The two reports and subnormalized joint branches coincide
individually, even at zero mass. Hence the continuation identity also
holds for functions that do not send the zero matrix to zero.
-/
namespace OwfCommit.PrintedCircuit.Static.Packet

open ClassicalInteraction
open CircuitContinuation (Report After Equivalent follow)
open FreshAncilla (Simple action)
open CircuitModel (physical)
open FiniteGateSet (basis)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 380000
set_option maxRecDepth 2700

variable {q : ℕ} (S : Simple q) (L : Fin (2^S.work) → Report) (t : Bits S.work → Report)
  (e : ∀ i, L i = t ((basis _).symm i))

theorem outcome_joint (i : Fin (2^S.work)) {r : ℕ} (σ : JointOperator (2^q) r) :
    ((physical S.rawWord).measure L).instrument.branch i σ =
      (action S.body S.valid t).instrument.branch (S.outcome i) σ :=
  S.raw_branch L i σ

include e

theorem outcome_report (i : Fin (2^S.work)) :
    ((physical S.rawWord).measure L).report i =
      (action S.body S.valid t).report (S.outcome i) :=
  (e i).trans (congrArg t (outcome_bits S i).symm)

theorem follow_eq {r : ℕ} (K : After (2^q) r) (σ : JointOperator (2^q) r) :
    follow ((physical S.rawWord).measure L) K σ =
      follow (action S.body S.valid t) K σ := by
  let A := action S.body S.valid t
  refine Eq.trans ?_ (S.outcome.sum_comp (fun j => K (A.report j) (A.instrument.branch j σ)))
  unfold follow
  apply Finset.sum_congr rfl
  intro i _
  rw [outcome_report S L t e i,outcome_joint S L t i σ]

theorem equivalent :
    Equivalent ((physical S.rawWord).measure L) (action S.body S.valid t) :=
  fun K _ σ => follow_eq S L t e K σ

theorem selected (test : Report → Bool) {r : ℕ} (σ : JointOperator (2^q) r) :
    CircuitDefer.selected ((physical S.rawWord).measure L) test σ =
      CircuitDefer.selected (action S.body S.valid t) test σ :=
  Equivalent.selected (equivalent S L t e) test σ

end
end OwfCommit.PrintedCircuit.Static.Packet
