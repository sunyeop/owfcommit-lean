import OwfCommit.Transcripts.Simulation.Wire

/-!
# Finite public paths with an arbitrary online monitor

A path carries a list of actual wire events and a positive, generally
subnormalized, joint output. The list and the branch maps are independent
of the log width, the log update function and the initial joint state.
-/
namespace OwfCommit.TranscriptBridge
open ClassicalInteraction InstrumentComposition Matrix SequentialVerifier
open scoped ComplexOrder
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 3000

variable {d m : ℕ} {Ω Ξ : Type} [Fintype Ω] [Fintype Ξ]

/-- Apply successive public events to a classical register. -/
def feed (δ : Update m) (a : Fin m) (events : List Event) : Fin m :=
  events.foldl (fun x e => δ e x) a

theorem feed_append (δ : Update m) (a : Fin m) (s t : List Event) :
    feed δ a (s ++ t) = feed δ (feed δ a s) t := List.foldl_append

abbrev Family (Ω : Type) [Fintype Ω] (d : ℕ) :=
  (m : ℕ) → Update m → Instrument Ω (d*m)

/-- A common finite expansion of an instrument branch for every monitor.
The weights are part of the quantum output. -/
structure Paths (J : Family Ω d) (z : Ω) where
  Index : Type
  [finite : Fintype Index]
  events : Index → List Event
  out : ∀ {r}, Index → JointOperator d r → JointOperator d r
  positive : ∀ {r} (i : Index) (ρ : JointOperator d r), ρ.PosSemidef → (out i ρ).PosSemidef
  law : ∀ m (δ : Update m) (a : Fin m) {r} (ρ : JointOperator d r),
    (J m δ).branch z (attach a ρ) = ∑ i, attach (feed δ a (events i)) (out i ρ)

attribute [instance] Paths.finite

namespace Paths

/-- An ordinary wire event is logged after the branch is selected. -/
def one (I : Instrument Ω d) (event : Ω → Event) (z : Ω) :
    Paths (d := d) (fun _ δ => monitor (fun o => δ (event o)) I) z where
  Index := Unit
  events _ := [event z]
  out _ := I.branch z
  positive _ _ := I.branch_pos z
  law _ _ _ _ _ := by rw [Fintype.sum_unique,monitor_attach]; rfl

/-- Adaptive composition preserves the *order* of the two event lists. -/
def bind {I : Family Ω d} {K : Ω → Family Ξ d} {z : Ξ}
    (first : ∀ o, Paths I o) (next : ∀ o, Paths (K o) z) :
    Paths (d := d) (fun m δ => thenBranch (I m δ) (fun o => K o m δ)) z where
  Index := Σ o : Ω, (first o).Index × (next o).Index
  events p := (first p.1).events p.2.1 ++ (next p.1).events p.2.2
  out p ρ := (next p.1).out p.2.2 ((first p.1).out p.2.1 ρ)
  positive p ρ h := (next p.1).positive _ _ ((first p.1).positive _ ρ h)
  law m δ a r ρ := by
    rw [thenBranch_branch,Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro o _
    rw [(first o).law,branch_sum,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [(next o).law]
    simp only [feed_append]

/-- A private random draw generates no public log entry. -/
def mix {K : Ω → Family Ξ d} {z : Ξ} (μ : PMF Ω) (next : ∀ o, Paths (K o) z) :
    Paths (d := d) (fun m δ => InstrumentComposition.mix μ (fun o => K o m δ)) z where
  Index := Σ o : Ω, (next o).Index
  events p := (next p.1).events p.2
  out p ρ := (μ p.1).toReal • (next p.1).out p.2 ρ
  positive p ρ h := ((next p.1).positive _ _ h).smul ENNReal.toReal_nonneg
  law m δ a r ρ := by
    rw [mix_branch,Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro o _
    rw [(next o).law,Finset.smul_sum]
    simp only [attach,Matrix.mul_smul,Matrix.smul_mul]

def hit {I : Family Unit d} (L : Paths I ()) :
    Paths (d := d) (fun m δ => mark true (I m δ)) true where
  Index := L.Index
  events := L.events
  out := L.out
  positive := L.positive
  law m δ a r ρ := by rw [mark_branch,ite_eq_left rfl,L.law]

def miss (I : Family Unit d) : Paths (d := d) (fun m δ => mark false (I m δ)) true where
  Index := Empty
  events := Empty.elim
  out i := Empty.elim i
  positive i := Empty.elim i
  law _ _ _ _ := by simp [mark_branch]

/-- Collect a disjoint family of selected branches. -/
def collect {I : Ω → Family Ξ d} {z : Ξ} {J : Family Unit d}
    (parts : ∀ o, Paths (I o) z)
    (eq : ∀ m (δ : Update m) {r} (σ : JointOperator (d*m) r),
      (J m δ).branch () σ = ∑ o, (I o m δ).branch z σ) :
    Paths J () where
  Index := Σ o : Ω, (parts o).Index
  events p := (parts p.1).events p.2
  out p := (parts p.1).out p.2
  positive p := (parts p.1).positive p.2
  law m δ a r ρ := by
    rw [eq,Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun o _ => (parts o).law m δ a ρ

def identity (d : ℕ) :
    Paths (d := d) (fun m _ => SequentialVerifier.identity (d*m)) () where
  Index := Unit
  events _ := []
  out _ ρ := ρ
  positive _ _ := id
  law _ _ _ _ _ := by rw [identity_branch,Fintype.sum_unique]; rfl

def seq {I J : Family Unit d} (L : Paths I ()) (R : Paths J ()) :
    Paths (d := d) (fun m δ => thenDo (I m δ) (J m δ)) () where
  Index := L.Index × R.Index
  events p := L.events p.1 ++ R.events p.2
  out p ρ := R.out p.2 (L.out p.1 ρ)
  positive p ρ h := R.positive _ _ (L.positive _ ρ h)
  law m δ a r ρ := by
    rw [thenDo_branch,L.law,branch_sum,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [R.law]
    simp only [feed_append]

def rounds {α : Type} {I : α → Family Unit d} (L : ∀ i, Paths (I i) ()) (ls : List α) :
    Paths (d := d) (fun m δ => sequence (ls.map (fun i => I i m δ))) () := by
  induction ls with
  | nil => exact identity d
  | cons i _ ih => exact seq (L i) ih

end Paths
end
end OwfCommit.TranscriptBridge
