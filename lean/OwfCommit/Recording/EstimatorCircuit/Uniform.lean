import OwfCommit.Recording.EstimatorCircuit.Slot
import OwfCommit.Recording.EstimatorCircuit.Report
import OwfCommit.Recording.TrialSubspace.Serve




/-! Uniform generation of the full estimator for either register layout. -/
namespace OwfCommit.EstimatorCircuit
open StackProgramCode StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin WordAlgorithmMul
open WordAlgorithmFlush WordAlgorithmRelease WordAlgorithmChoose
open ResponseSamplerData (Serves)
open GuessCircuitCompile (Device Emits)
open TrialSubspace TrialSubspace.Emit
open TrialWireCopy (eraseRun)
open TrialWirePlan (schedule)
open CoherentSimulationPad (port zeros)
open RepairOperation (label)
open SimulatorCost (backward)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r p m k j g n : X → ℕ} {u : X → Word}
    {D : ∀ x, Device (2^p x)}

theorem program_serves (ok : ∀ x, (D x).word.bits+4 ≤ m x)
    (time : ∀ x, budget (D x) (m x) ≤ k x)
    (fit : Fits r u) (P : Computes r u (digits p)) (M : Computes r u (digits m))
    (K : Computes r u (digits k)) (N : Computes r u (digits n)) (E : Emits r u D) :
    Serves r u (fun x => (program (D x) (ok x) (time x) (n x)).plan)
      (fun x => 12*(n x+1)+7) (fun _ => label) := by
  let Q := plus fit P M
  have lim := fun i => enough (D i) (time i)
  have hp := fun i => (Nat.le_add_right (p i) (m i)).trans (lim i).1
  have hq := fun i => (lim i).1
  have T := turn_commands ok fit P M E

  refine planned_serves
    (e₀ := fun x => port (p := p x) rfl (zeros (m x)))
    (F₁ := fun x => schedule (rotationWord (D x) (ok x)) (rot_len (D x) (ok x) (time x)))
    (R₁ := fun x => schedule (backward (rotationWord (D x) (ok x)))
      ((back_len _).trans_le (rot_len (D x) (ok x) (time x))))
    (F₂ := fun x => schedule (turnWord (p x) (ok x)) (turn_len (D x) (ok x) (time x)))
    (R₂ := fun x => schedule (backward (turnWord (p x) (ok x)))
      ((back_len _).trans_le (turn_len (D x) (ok x) (time x))))
    (M₁ := fun x => matchRun (D x) (ok x) (lim x).2.2.2.1)
    (M₂ := fun x => blankRun (p := p x) (lim x).2.1 (lim x).2.2.2.2)
    (W := fun x => eraseRun (suffix (p x) (m x)) (lim x).2.2.1)
    hp hq fit P Q K N (port_decoder (p := p) fit M)
    (forward_serves ok time fit P M E) (inverse_serves ok time fit P M E) ?_ ?_
    (match_serves ok time fit P M K E) (blank_serves time fit P M K)
    (erase_serves (fun x => (lim x).2.2.1) fit Q M K (suffix_code fit P M))
  · exact bare_serves (W := fun x => turnWord (p x) (ok x))
      (fun x => turn_len (D x) (ok x) (time x)) T
  · exact bare_serves (W := fun x => backward (turnWord (p x) (ok x)))
      (fun x => (back_len _).trans_le (turn_len (D x) (ok x) (time x)))
      (inv_commands fit T)

theorem slot_serves (ok : ∀ x, (D x).word.bits+4 ≤ j x+2+(g x+2))
    (time : ∀ x, budget (D x) (j x+2+(g x+2)) ≤ k x)
    (fit : Fits r u) (P : Computes r u (digits p))
    (J : Computes r u (digits j)) (G : Computes r u (digits g))
    (K : Computes r u (digits k)) (N : Computes r u (digits n)) (E : Emits r u D) :
    Serves r u (fun x => (slot (D x) (j x) (g x) (ok x) (time x) (n x)).plan)
      (fun x => 12*(n x+1)+7) (fun _ => label) := by
  have M := plus fit (plus fit J (number fit 2)) (plus fit G (number fit 2))
  have U := program_serves ok time fit P M K N E
  have T : Serves r u (fun i => (program (D i) (ok i) (time i) (n i)).plan)
      (fun i => estimateTicks (n i)) (fun _ => label) := by
    simpa only [estimateTicks_eq] using U
  have S := adjust_serves (C := fun i => program (D i) (ok i) (time i) (n i))
    (fun i => dim_slot (p i) (j i) (g i)) T
  simpa only [slot,estimateTicks_eq] using S

end
end OwfCommit.EstimatorCircuit
