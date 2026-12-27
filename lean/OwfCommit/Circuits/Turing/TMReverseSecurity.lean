import OwfCommit.Circuits.Turing.TMReverseSecurityLog

/-!
# One reduction and one simulator selection

The compiler is the original reduction D. The verifier translation
selects both the retained-output simulator and the separately logged
one. There is no change of reduction, protocol or negligible error.
-/
namespace OwfCommit.CircuitTMReverse.ArrayNetwork

open ArgumentReduction RelationExecution
open CircuitModel (Network comparison)
open InputSizedVerifier (native)
open SharedOpeningProgram (Hardware)
open SZKApproximateRepeats (RoundFamily)

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2600

variable {K : ReductionModel} {R : Relation} {D : WitnessPreservingReduction K R}
  {Hs Ms : ℕ → Type} (F : ∀ n, CompactReceiver.Codec (Hs n))
  (L : ∀ n, CompactReceiver.Incoming (Hs n) (Ms n))
  {S : RoundFamily native} {P : BitProtocol}

theorem Security.joint {q : ArrayNetwork → Hardware} (h : Security D S P q)
    (A : ArrayNetwork) (M : Hardware) (n : ℕ) (X : TrueSample R) :
    (views D S q).views P A M n X = (comparison D F L S).views P (q A) M n X :=
  joint_views D F L S A (h.exact A) M n X

variable {F L}

theorem transfer_logged {s : Network → Hardware}
    (old : Network.Security D S P s) (record : Network.Logged D F L S P s) :
    Security D S P (select s) ∧ Logged D F L S P (select s) :=
  ⟨transfer D S old,logged D F L S record⟩

theorem common (h : ∃ s, Network.Security D S P s ∧ Network.Logged D F L S P s) :
    ∃ q, Security D S P q ∧ Logged D F L S P q := by
  obtain ⟨s,old,record⟩ := h
  exact ⟨select s,transfer_logged old record⟩

theorem security (binding : CollapseBinding Network.execution P)
    (h : ∃ s, Network.Security D S P s ∧ Network.Logged D F L S P s) :
    CollapseBinding execution P ∧ ∃ q, Security D S P q ∧ Logged D F L S P q :=
  ⟨(binding_iff P).mpr binding,common h⟩

end OwfCommit.CircuitTMReverse.ArrayNetwork
