import OwfCommit.Recording.HeavySources.RetainedRead
import OwfCommit.Recording.HeavySources.HistoryWorkspace

/-!
# Reading the source recorder at its stopping time

At a reachable terminal state the local basis measurement has the same distribution as a
forward trial on a fresh workspace. Earlier copies may still occupy slots outside the
remaining blank window.
-/
namespace OwfCommit.HeavyStoppedRead

open ClassicalInteraction NativeSenderOpening ProverInstruments SourceStopExecution SourceStopExecution.Recorder
open HeavyHistoryWorkspace RetainedWorkspace HeavyRetainedRead
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] {d : ℕ} (J : Instrument X d) (W r : ℕ) [NeZero W]
  {sites padded estimates seeds indices fingerprints T : ℕ} {Image : Type}
  (single : Operations sites padded (d * InstrumentDilation.workspace J) estimates seeds indices fingerprints Image)
  (est : Instrument (Option (Fin estimates)) d)
  [Nonempty (Fin seeds)] [Nonempty (Fin padded)] [Nonempty (Fin T)]
local notation "R₀" => cyclic J W r single est
open private OwfCommit.RetainedWorkspace.layout from OwfCommit.Simulation.RetainedWorkspace

/-- Observe the same local basis as on a new data/workspace pair,
at the terminal posterior of the actual cyclic recorder. -/
theorem basis (fits : T ≤ W) (reference : Fin r) (initial : State d)
    {out : SourceCapture.Capture T padded (dim J W r) estimates seeds indices fingerprints}
    (seen : out ∈ (SourceCapture.measure (T := T) R₀ (initialized J W r reference initial)).support)
    {e : Fin estimates} {ρ : State (dim J W r)} (term : out.terminal = some (e,ρ)) :
    (Quantum.basis (Quantum.rotate (R₀).lookahead ρ)).map
      (Prod.fst ∘ OwfCommit.RetainedWorkspace.layout J W r 0) =
      Quantum.basis (Quantum.rotate (TrialDilation.forward J)
        (HeavyBasisLaw.initialized J (sender J W r 0 ρ))) :=
  forward_basis J W r 0 ρ (cyclic_terminal_head_blank J W r single est fits reference initial seen term)

/-- Any classical processing of the quantum register has its actual Born
distribution at the stop, jointly with the same realized log. -/
theorem read {Y : Type} (decode : Fin (d * InstrumentDilation.workspace J) → Y)
    (fits : T ≤ W) (reference : Fin r) (initial : State d)
    {out : SourceCapture.Capture T padded (dim J W r) estimates seeds indices fingerprints}
    (seen : out ∈ (SourceCapture.measure (T := T) R₀ (initialized J W r reference initial)).support)
    {e : Fin estimates} {ρ : State (dim J W r)} (term : out.terminal = some (e,ρ)) :
    (Quantum.basis (Quantum.rotate (R₀).lookahead ρ)).map
      (decode ∘ Prod.fst ∘ OwfCommit.RetainedWorkspace.layout J W r 0) =
      (Quantum.basis (Quantum.rotate (TrialDilation.forward J)
        (HeavyBasisLaw.initialized J (sender J W r 0 ρ)))).map decode := by
  rw [← PMF.map_comp,basis J W r single est fits reference initial seen term]

/-- A later source copy can start with the preceding slots still in use.
Only the remaining blank window is needed for its final observation. -/
theorem read_window {Y : Type} (decode : Fin (d * InstrumentDilation.workspace J) → Y)
    (used : ℕ) (start : Memory (dim J W r)) (fits : used+T ≤ W)
    (window : BlankWindow J W r used start)
    {out : SourceCapture.Capture T padded (dim J W r) estimates seeds indices fingerprints}
    (seen : out ∈ (SourceCapture.measure (T := T) R₀ start).support)
    {e : Fin estimates} {ρ : State (dim J W r)} (term : out.terminal = some (e,ρ)) :
    (Quantum.basis (Quantum.rotate (R₀).lookahead ρ)).map
      (decode ∘ Prod.fst ∘ OwfCommit.RetainedWorkspace.layout J W r 0) =
      (Quantum.basis (Quantum.rotate (TrialDilation.forward J)
        (HeavyBasisLaw.initialized J (sender J W r 0 ρ)))).map decode := by
  have windowAfter := measure_blank J W r R₀ 0 (cyclic_locality J W r single est) used start window seen term
  have fresh : BlankAt J W r 0 ρ.density := by
    apply windowAfter
    have := out.stop.isLt
    simp only [Fin.val_zero,Nat.zero_add]
    omega
  rw [← PMF.map_comp]
  exact congrArg (PMF.map decode) (forward_basis J W r 0 ρ fresh)

end
end OwfCommit.HeavyStoppedRead
