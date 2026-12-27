import OwfCommit.Recording.ParentCircuit.Bind
import OwfCommit.Circuits.MeasuredPrograms.ExtendCode

/-! The sender-only parent controller runs on the same memory as
the estimator. The extra slots remain blank through the mask exchange. -/
namespace OwfCommit.ParentCircuitLift

open ClassicalInteraction Matrix RepairOperation TrialSubspace
open HeavyParentInstrument NativeSenderOpening PublicHashKey
open ResponseSamplerEmbed (Realizes)
open SourceCircuit (Discards)
open SenderMachine (memory interpreter width)
open HeavyFreshTrial (Opened)
open WordAlgorithmTrace (record)
open ParentCircuit (room run member ticks limit Report within supported)
open TrialWireValid (size start)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] ProtocolGrid.schedule RepairOperation.ipull
  HeavyFreshTrial.fresh HeavyParentInstrument.atCopy

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}
    (A : SenderMachine.Program) (I : Index F) (f : FunctionFamily d) (n : ℕ)
    (h : (ProtocolGrid.schedule I.wire f).normal n = true)
    (i : Fin ((ProtocolGrid.schedule I.wire f).copies.count n))
    (t : Transcript) (c : Message) (k : ℕ) (cap : room A I f n h i ≤ k) (j g : ℕ)

local notation "P₀" => PublicTheorem.protocol I.wire f
local notation "C₀" => interpreter.circuit P₀ A n
local notation "R₀" => ExchangeGrammar.rule I.wire f
local notation "e₀" => start (p := width A n) rfl j g
local notation "D₀" => size (width A n) j g
local notation "P₁" => run A I f n h i t c k cap

def parent : Run (Option Report) D₀ k (ticks I f n h i) :=
  ⟨MeasuredProgramExtend.extend j g (P₁).plan,MeasuredProgramExtend.bounded j g _ (P₁).bound⟩

local notation "P₂" => parent A I f n h i t c k cap j g

theorem lifted :
    Realizes e₀ (P₂).plan (ticks I f n h i)
      (atCopy I f C₀ n h i (some (t,c))) := by
  intro E
  exact (MeasuredProgramExtend.eval_extend j g (P₁).plan (ticks I f n h i) E).trans
    (ParentCircuit.realizes P₀ A I f n h i t c k cap (fun v => (E v).submatrix e₀ e₀))

variable {Y : Type} {s u : ℕ}
    (S : Transcript → Message → Message → Run Y (size (width A n) j g) k s)
    (Q : Transcript → Message → Message → Run (Opened I f n) (size (width A n) j g) k u)

local notation "len₀" => ticks I f n h i + (s+u)

def combined : Run (Opened I f n) D₀ k (len₀) :=
  SourceCircuit.schedule C₀ P₂ S Q none

def guarded : Run (Opened I f n) D₀ k (len₀) :=
  if member A I f n h i t c then combined A I f n h i t c k cap j g S Q
  else TrialSubspace.idle none

variable (impl : InstrumentReflection.Implementation (interpreter.circuit
      (PublicTheorem.protocol I.wire f) A n))
    (sign : Bool) (positive : 1 ≤ n) (small : Fin (memory A n))
    {Z : Type} [Fintype Z] (T : Transcript → Message → Message → Instrument Z (memory A n))

variable (hs : ∀ a (m v : Message), (record a).length + m.length + v.length ≤ limit A I f n h i t c →
      Discards (start (p := width A n) rfl j g) (S a m v) (T a m v))
    (hq : ∀ a (m v : Message), (record a).length + m.length + v.length ≤ limit A I f n h i t c →
      Exact (start (p := width A n) rfl j g) (Q a m v).plan u
        (HeavyFreshTrial.fresh I f (interpreter.circuit (PublicTheorem.protocol I.wire f) A n)
          (ExchangeGrammar.rule I.wire f) n i h impl sign positive small a m v))

include hs hq

theorem native_exact :
    Exact e₀ (combined A I f n h i t c k cap j g S Q).plan (len₀)
      (TerminalLiftSource.native I f C₀ n h impl sign positive small T i t c) := by
  exact supported C₀ P₂ S Q none (J := T)
    (K := HeavyFreshTrial.fresh I f C₀ R₀ n i h impl sign positive small)
    (lifted A I f n h i t c k cap j g)
    (fun a m v out => hs a m v (within A I f n h i t c k cap (v := (a,m,v)) out))
    (fun a m v out => hq a m v (within A I f n h i t c k cap (v := (a,m,v)) out))

theorem trial_exact :
    Exact e₀ (guarded A I f n h i t c k cap j g S Q).plan (len₀)
      (TerminalLiftSource.trial I f C₀ n h impl sign positive small T i t c) := by
  by_cases ok : member A I f n h i t c
  · rw [guarded,ite_eq_left ok,TerminalLiftSource.trial]
    split
    case isFalse bad => exact False.elim (bad ok)
    exact native_exact A I f n h i t c k cap j g S Q impl sign positive small T hs hq
  · rw [guarded,ite_eq_right ok,TerminalLiftSource.trial]
    split
    case isTrue good => exact False.elim (ok good)
    intro E
    simp only [TrialSubspace.idle,ResponseSamplerLocal.eval_constant]
    exact (TerminalLiftSource.halt_pull (d := memory A n) (none : Opened I f n)
      (fun y => (E y).submatrix e₀ e₀)).symm

end
end OwfCommit.ParentCircuitLift
