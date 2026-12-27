import OwfCommit.Recording.TrialSubspace.Base

/-! Wrap a finite list of gates in a one-step measured schedule. The
suffix has zero qubits, so the entire logical state remains available. -/
namespace OwfCommit.TrialWirePlan

open ClassicalInteraction Matrix SimulatorCost FiniteGateSet
open MeasuredProgramPlan RepairOperation TrialSubspace
open CoherentSimulationPad (slice)
open ProverResponseLaw (insert)
open scoped Classical

open private OwfCommit.GateStreamPaddingObservation.run_cast from OwfCommit.Circuits.Gates.GateStreamPaddingObservation
open private OwfCommit.RecorderInstrument.linearGate from OwfCommit.Recording.RecorderInstrument

noncomputable section
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {D d k : ℕ} (g : List (Step gates D))

private theorem dim (D : ℕ) : D = D * 2^0 := by simp

private theorem cast (i : Fin D) :
    Fin.cast (dim D) i = finProdFinEquiv (i,0) := by
  apply Fin.ext
  change i.val = 0 + 2^0 * i.val
  simp

def bare : SharedOpening.Word D D where
  env := 0
  blank := ⟨Fin.cast (dim D),Fin.cast_injective _⟩
  gates := (dim D ▸ g)

theorem bare_length : (bare g).gates.length = g.length := by
  have h {a b : ℕ} (E : a = b) (u : List (Step gates a)) :
      (E ▸ u : List (Step gates b)).length = u.length := by subst b; rfl
  exact h (dim D) g

theorem bare_slice : slice (bare g) 0 = run g := by
  ext i j : 1
  rw [slice,AdaptiveVerifierBranch.wordKraus_entry]
  change run (dim D ▸ g : List (Step gates (D * 2^0))) (finProdFinEquiv (i,0)) (Fin.cast (dim D) j) = _
  rw [← cast, OwfCommit.GateStreamPaddingObservation.run_cast]

def plan : Plan Unit D k := ⟨fun _ => some (bare g), fun _ => ()⟩

theorem bounded (h : g.length ≤ k) : Bounded (plan (k := k) g) 1 := by
  intro hist _ W hW
  change some (bare g) = some W at hW
  obtain rfl := Option.some.inj hW
  exact ⟨cast,Nat.zero_le _,(bare_length g).trans_le h⟩

def schedule (h : g.length ≤ k) : Run Unit D k 1 := ⟨plan g, bounded g h⟩

theorem observe (E : Unit → Operator D) :
    eval (plan (k := k) g) 1 [] E = (run g)ᴴ * E () * run g := by
  change (∑ i : Fin 1, (slice (bare g) i)ᴴ * E () * slice (bare g) i) = _
  rw [Fin.sum_univ_one,bare_slice]

theorem restrict (s : Fin d ↪ Fin D) (E : Operator D) :
    E.submatrix s s = (insert s)ᴴ * E * insert s := by
  ext i j : 1
  simp [Matrix.submatrix_apply,Matrix.mul_apply,ProverResponseLaw.insert,mul_ite,ite_mul]

theorem restrict_gate (s : Fin d ↪ Fin D) (L : Operator d)
    (h : run g * insert s = insert s * L) (E : Unit → Operator D) :
    (eval (plan (k := k) g) 1 [] E).submatrix s s = Lᴴ * (E ()).submatrix s s * L := by
  rw [observe,restrict,restrict]
  calc
    _ = (run g * insert s)ᴴ * E () * (run g * insert s) := by
      simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = _ := by rw [h]; simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem forward_exact (s : Fin d ↪ Fin D) (U : Matrix.unitaryGroup (Fin d) ℂ)
    (h : run g * insert s = insert s * (U : Operator d)) :
    Exact s (plan (k := k) g) 1 (RecorderInstrument.applyGate U) := by
  intro E
  rw [restrict_gate g s _ h]
  simp only [ipull,RecorderInstrument.applyGate,OwfCommit.RecorderInstrument.linearGate,Fintype.sum_unique]

theorem reverse_exact (s : Fin d ↪ Fin D) (U : Matrix.unitaryGroup (Fin d) ℂ)
    (h : run g * insert s = insert s * (U : Operator d)ᴴ) :
    Exact s (plan (k := k) g) 1 (RecorderInstrument.reverseGate U) := by
  intro E
  rw [restrict_gate g s _ h]
  simp only [ipull,RecorderInstrument.reverseGate,OwfCommit.RecorderInstrument.linearGate,Fintype.sum_unique]

end
end OwfCommit.TrialWirePlan
