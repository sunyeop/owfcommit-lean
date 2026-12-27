import OwfCommit.Extraction.TerminalLift.SourceBase
import OwfCommit.Extraction.TerminalLift.SourceReset

/-! The second branch is an identity on a parse failure. Otherwise its
actual output register is reset, and the sampled witness law determines
the entire observable action, including its failure atom. -/
namespace OwfCommit.TerminalLiftSource
open Matrix ClassicalInteraction NativeSenderOpening ProverInstruments
open HeavyWorkspaceSender TrialSubspace.Bank PublicHashKey RepairOperation
open MeasuredProgramPlan EffectBound HeavyParentInstrument RootCircuitDual
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false

open SourceStopExecution InstrumentReflection HeavyWorkspaceReflection HeavyFreshTrial
open KeyInjection (Tape)
open private OwfCommit.HeavyReflectedMarginal.opened_reduce
  OwfCommit.HeavyReflectedMarginal.parse_reduced from OwfCommit.Recording.HeavySources.ReflectedMarginal
open private OwfCommit.HeavyFreshTrial.fixed from OwfCommit.Recording.HeavySources.FreshTrial

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) {w : ℕ} (L : Layout C.memory w) (O : Layout C.output w)
  (z : Fin w) (R : PublicStop.Rule) (n : ℕ)
  (i : Fin ((ProtocolGrid.schedule I.wire f).copies.count n))
  (normal : (ProtocolGrid.schedule I.wire f).normal n = true)
  (U : Implementation C) (negate : Bool) (positive : 1 ≤ n)

local notation "A" => ProtocolGrid.schedule I.wire f
local notation "P₀" => R.protocol (A).copies.protocol
local notation "B" => circuit C L O z
local notation "U₊" => implementation C L O z U

theorem dichotomy (small : Fin C.memory) (a : Tape A n) (t : Transcript) (c : C.Control) :
    let T := terminal I f C R n i normal U negate positive small a t c
    if (SecondReadout.parse A R C n i ⟨a,t,c,C.initial⟩).isSome then
      Resets T small else ∀ M : Opened I f n → Operator C.memory, ipull T M = M none := by
  unfold terminal HeavyWitnessInstrument.native
  dsimp only
  cases SecondReadout.parse A R C n i ⟨a,t,c,C.initial⟩ with
  | none =>
    dsimp only [Option.isSome_none,Bool.false_eq_true,ite_false]
    intro M
    rw [ipull_readout,halt_pull]
    rfl
  | some D =>
    dsimp only [Option.isSome_some,ite_true]
    exact resets_map (resets_map (resets_read _ _) _) _

theorem terminal_factor (large : Fin L.dim) (a : Tape A n) (t : Transcript) (c : C.Control) :
    Factors L (terminal I f C R n i normal U negate positive (L.coordinates large).1 a t c)
      (terminal I f B R n i normal U₊ negate positive large a t c) := by
  let p : Position B P₀ n := ⟨a,t,c,(B).initial⟩
  have drop : forget C L O z P₀ n p = ⟨a,t,c,C.initial⟩ := by
    simp only [forget,p,circuit,Layout.reducedState_initialized]
  have eq := congrArg Option.isSome
    (OwfCommit.HeavyReflectedMarginal.parse_reduced I f C L O z R n i p)
  rw [Option.isSome_map,drop] at eq
  have small := dichotomy I f C R n i normal U negate positive (L.coordinates large).1 a t c
  have big := dichotomy I f B R n i normal U₊ negate positive large a t c
  unfold p at eq
  dsimp only at small big
  rw [eq] at big
  by_cases flag : (SecondReadout.parse A R C n i ⟨a,t,c,C.initial⟩).isSome = true
  · rw [ite_eq_left flag] at small big
    apply resets_factor L _ _ large _ small big
    intro ρ
    exact (terminal_law I f B R n i normal U₊ negate positive large ⟨a,t,c,ρ⟩).trans
      ((OwfCommit.HeavyReflectedMarginal.opened_reduce I f C L O z R n i U negate positive normal
        (some ⟨a,t,c,ρ⟩)).trans
        (terminal_law I f C R n i normal U negate positive (L.coordinates large).1
          ⟨a,t,c,L.reducedState ρ⟩).symm)
  · rw [ite_eq_right flag] at small big
    intro M
    rw [big,small]

theorem fixed_factor (large : Fin L.dim) (a : Tape A n) (t : Transcript) (m : Message) (c : C.Control) :
    Factors L (OwfCommit.HeavyFreshTrial.fixed I f C R n i normal U negate positive (L.coordinates large).1 a t m c)
      (OwfCommit.HeavyFreshTrial.fixed I f B R n i normal U₊ negate positive large a t m c) := by
  let T := terminal I f C R n i normal U negate positive (L.coordinates large).1
  let T' := terminal I f B R n i normal U₊ negate positive large
  let start := BranchExecution.answerAt A n i + 1
  let len := (P₀).rounds n - start
  have tail := suffix C L O z (P := P₀) (n := n) none (R.valid n) (T := T) (U := T')
    (terminal_factor I f C L O z R n i normal U negate positive large) start len
  have last := prior C L O z (P := P₀) (n := n) none (R.valid n) tail (BranchExecution.answerAt A n i)
  exact routed C L O z (P := P₀) (n := n) none last a
    (TrialDilation.destination (C := C) (P := P₀) (n := n) (R.valid n) a t (some (m,c)))

theorem fresh_factor (large : Fin L.dim) (t : Transcript) (m : Message) (c : C.Control) :
    Factors L (fresh I f C R n i normal U negate positive (L.coordinates large).1 t m c)
      (fresh I f B R n i normal U₊ negate positive large t m c) := by
  unfold fresh
  let _ : Fintype (Index.Keys F n) := I.finiteKeys n
  apply mixed L _
  intro key
  apply mixed L _
  intro second
  apply mixed L _
  intro later
  exact fixed_factor I f C L O z R n i normal U negate positive large _ t m c

end
end OwfCommit.TerminalLiftSource
