import V19HeavyRetainedRead
import V19HeavyHistoryWorkspace

namespace OwfCommit.V19HeavyStoppedRead

open ClassicalInteraction NativeSenderOpening ProverInstruments SourceStopExecution SourceStopExecution.Recorder
open V19HeavyHistoryWorkspace V19RetainedWorkspace V19HeavyRetainedRead
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] {d : ℕ} (J : Instrument X d) (W r : ℕ) [NeZero W]
  {sites padded estimates seeds indices fingerprints T : ℕ} {Image : Type}
  (single : Operations sites padded (d * InstrumentDilation.workspace J) estimates seeds indices fingerprints Image)
  (est : Instrument (Option (Fin estimates)) d)
  [Nonempty (Fin seeds)] [Nonempty (Fin padded)] [Nonempty (Fin T)]
local notation "R₀" => cyclic J W r single est
open private OwfCommit.V19RetainedWorkspace.layout from V19RetainedWorkspace

/-- Observe the same local basis as on a new data/workspace pair,
at the terminal posterior of the actual cyclic recorder. -/
theorem basis (fits : T ≤ W) (reference : Fin r) (initial : State d)
    {out : V19SourceCapture.Capture T padded (dim J W r) estimates seeds indices fingerprints}
    (seen : out ∈ (V19SourceCapture.measure (T := T) R₀ (initialized J W r reference initial)).support)
    {e : Fin estimates} {ρ : State (dim J W r)} (term : out.terminal = some (e,ρ)) :
    (Quantum.basis (Quantum.rotate (R₀).lookahead ρ)).map
      (Prod.fst ∘ OwfCommit.V19RetainedWorkspace.layout J W r 0) =
      Quantum.basis (Quantum.rotate (V19TrialDilation.forward J)
        (V19HeavyBasisLaw.initialized J (sender J W r 0 ρ))) :=
  forward_basis J W r 0 ρ (cyclic_terminal_head_blank J W r single est fits reference initial seen term)

/-- Any classical processing of the quantum register has its actual Born
distribution at the stop, jointly with the same realized log. -/
theorem read {Y : Type} (decode : Fin (d * InstrumentDilation.workspace J) → Y)
    (fits : T ≤ W) (reference : Fin r) (initial : State d)
    {out : V19SourceCapture.Capture T padded (dim J W r) estimates seeds indices fingerprints}
    (seen : out ∈ (V19SourceCapture.measure (T := T) R₀ (initialized J W r reference initial)).support)
    {e : Fin estimates} {ρ : State (dim J W r)} (term : out.terminal = some (e,ρ)) :
    (Quantum.basis (Quantum.rotate (R₀).lookahead ρ)).map
      (decode ∘ Prod.fst ∘ OwfCommit.V19RetainedWorkspace.layout J W r 0) =
      (Quantum.basis (Quantum.rotate (V19TrialDilation.forward J)
        (V19HeavyBasisLaw.initialized J (sender J W r 0 ρ)))).map decode := by
  rw [← PMF.map_comp,basis J W r single est fits reference initial seen term]

/-- A later source copy can start with the preceding slots still in use.
Only the remaining blank window is needed for its final observation. -/
theorem read_window {Y : Type} (decode : Fin (d * InstrumentDilation.workspace J) → Y)
    (used : ℕ) (start : Memory (dim J W r)) (fits : used+T ≤ W)
    (window : BlankWindow J W r used start)
    {out : V19SourceCapture.Capture T padded (dim J W r) estimates seeds indices fingerprints}
    (seen : out ∈ (V19SourceCapture.measure (T := T) R₀ start).support)
    {e : Fin estimates} {ρ : State (dim J W r)} (term : out.terminal = some (e,ρ)) :
    (Quantum.basis (Quantum.rotate (R₀).lookahead ρ)).map
      (decode ∘ Prod.fst ∘ OwfCommit.V19RetainedWorkspace.layout J W r 0) =
      (Quantum.basis (Quantum.rotate (V19TrialDilation.forward J)
        (V19HeavyBasisLaw.initialized J (sender J W r 0 ρ)))).map decode := by
  have windowAfter := measure_blank J W r R₀ 0 (cyclic_locality J W r single est) used start window seen term
  have fresh : BlankAt J W r 0 ρ.density := by
    apply windowAfter
    have := out.stop.isLt
    simp only [Fin.val_zero,Nat.zero_add]
    omega
  rw [← PMF.map_comp]
  exact congrArg (PMF.map decode) (forward_basis J W r 0 ρ fresh)

end
end OwfCommit.V19HeavyStoppedRead

