import OwfCommit.Circuits.Interactions.Continuation
import OwfCommit.Transcripts.Simulation.Log

/-!
# Preserving a classical label under an adaptive call

A widened implementation acts like the old one with a deterministic
update on the extra register. The result is compared under every
zero-preserving continuation on the enlarged system, with any reference.
The original and compiled actions may have different outcome types.
-/
namespace OwfCommit.TranscriptCircuit

open ClassicalInteraction Matrix ProverInstruments
open CircuitContinuation (After Report Equivalent follow idle idle_branch idle_follow)
open TranscriptBridge (attach sector sector_ext sector_sum attach_sum)
open CircuitDefer (selected)
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 520000
set_option maxRecDepth 2300

variable {d m r : ℕ}

def Attaches (S : Action Message d) (T : Action Message (d*m)) (f : Fin m → Fin m) : Prop :=
  ∀ {r : ℕ} (a : Fin m) (ρ : JointOperator d r) (K : After (d*m) r),
    (∀ x, K x 0 = 0) →
      follow T K (attach a ρ) =
        ∑ i, K (S.report i) (attach (f a) (S.instrument.branch i ρ))

namespace Attaches

variable {S S' : Action Message d} {T T' : Action Message (d*m)} {f g : Fin m → Fin m}

theorem right (h : Attaches S T f) (e : Equivalent T T') : Attaches S T' f := by
  intro r a ρ K z
  exact (e K z _).symm.trans (h a ρ K z)

/-- The old action is tested after adjoining the new label. To apply
its continuation equivalence we compare each pair of output sectors,
including their off-diagonal entries. -/
theorem left (h : Attaches S T f) (e : Equivalent S S') : Attaches S' T f := by
  intro r a ρ K z
  rw [h a ρ K z]
  apply sector_ext
  intro i j
  rw [sector_sum,sector_sum]
  exact e (fun x σ => sector i j (K x (attach (f a) σ)))
    (fun x => by simp [attach,z,sector]) ρ

theorem congr (h : Attaches S T f) (e : f = g) : Attaches S T g := e ▸ h

theorem idle (d m : ℕ) :
    Attaches (CircuitContinuation.idle d) (CircuitContinuation.idle (d*m)) id := by
  intro r a ρ K _
  rw [idle_follow]
  change K none (attach a ρ) = ∑ i : Fin 1, K none (attach a
    ((CircuitContinuation.idle d).instrument.branch i ρ))
  rw [Fintype.sum_unique]
  change _ = K none (attach a ((CircuitContinuation.idle d).instrument.branch (0 : Fin 1) ρ))
  rw [idle_branch]

theorem post (h : Attaches S T f) (a b : Fin m) (ρ : JointOperator d r)
    (K : After d r) (L : After (d*m) r) (z : ∀ x, L x 0 = 0)
    (next : ∀ x σ, L x (attach (f a) σ) = attach b (K x σ)) :
    follow T L (attach a ρ) = attach b (follow S K ρ) := by
  rw [h a ρ L z,follow,attach_sum]
  exact Finset.sum_congr rfl fun i _ => next _ _

theorem selected (h : Attaches S T f) (a : Fin m) (ρ : JointOperator d r)
    (test : Report → Bool) :
    CircuitDefer.selected T test (attach a ρ) =
      attach (f a) (CircuitDefer.selected S test ρ) := by
  exact h.post a (f a) ρ (fun x σ => if test x then σ else 0)
    (fun x σ => if test x then σ else 0) (fun _ => by simp)
    (by intro x σ; split <;> simp [attach])

end Attaches
end
end OwfCommit.TranscriptCircuit
