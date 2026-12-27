import OwfCommit.Recording.ParentCircuit.Basic
import OwfCommit.Recording.SourceCircuit.Bind
import OwfCommit.Recording.Construction.Support

/-! Compose the parent controller with the stopped root and the fresh
trial. Only answers emitted by the parent must fit the two consumers. -/
namespace OwfCommit.ParentCircuit

open ClassicalInteraction Matrix MeasuredProgramPlan RepairOperation TrialSubspace
open TrialSubspace.Bank RootCircuitRead
open UniformEstimateRepair
open HeavyParentInstrument NativeSenderOpening PublicHashKey
open ResponseSamplerEmbed (Realizes realizes_constant)
open SourceCircuit (Discards follow)
open RecorderConstructionSupport (Output)
open SenderMachine (memory interpreter)
open HeavyFreshTrial (Opened)
open WordAlgorithmTrace (record)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.HeavyPreparation.afterStop from OwfCommit.Recording.HeavySources.Preparation

section
variable {D k r s t : ℕ} {X Y : Type} [Fintype X] (C : Circuit)
    (P : Run (MaskRoute C) D k r)
    (S : Transcript → Message → C.Control → Run Y D k s)
    (Q : Transcript → Message → C.Control → Run X D k t) (abort : X)

theorem supported {e : Fin C.memory ↪ Fin D} {W : Program (MaskRoute C) C.memory}
    {Z : Type} [Fintype Z] {J : Transcript → Message → C.Control → Instrument Z C.memory}
    {K : Transcript → Message → C.Control → Instrument X C.memory}
    (h : Realizes e P.plan r W)
    (hs : ∀ a m c, Output P.plan r (some (a,m,c)) → Discards e (S a m c) (J a m c))
    (hq : ∀ a m c, Output P.plan r (some (a,m,c)) → Exact e (Q a m c).plan t (K a m c)) :
    let V := withTerminal (C := C) abort
      (fun a m c => OwfCommit.HeavyPreparation.afterStop (J a m c) (K a m c)) W
    Exact e (SourceCircuit.schedule C P S Q abort).plan (r+(s+t))
      (RecorderMarginals.readout V.instrument V.report) := by
  let post := fun a m c => OwfCommit.HeavyPreparation.afterStop (J a m c) (K a m c)
  let Z₀ := withTerminal (C := C) abort post W
  have q : Realizes e (SourceCircuit.schedule C P S Q abort).plan (r+(s+t)) Z₀ := by
    refine RecorderConstructionSupport.realizes (s := s+t)
      (Q := fun x => (SourceCircuit.next C S Q abort x).plan)
      (V := fun x : MaskRoute C => x.elim (Program.pure abort C.memory)
        (fun (a,m,c) => Program.ofInstrument (post a m c))) h ?_
    rintro (_ | ⟨a,m,c⟩) occurs
    · exact realizes_constant abort
    · exact fun A => follow e (hs a m c occurs) (hq a m c occurs) A
  dsimp only
  intro A
  rw [ipull_readout]
  exact q A
end

attribute [local irreducible] ProtocolGrid.schedule RepairOperation.ipull
  HeavyFreshTrial.fresh HeavyParentInstrument.atCopy

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}
    (A : SenderMachine.Program) (I : Index F) (f : FunctionFamily d) (n : ℕ)
    (h : (ProtocolGrid.schedule I.wire f).normal n = true)
    (i : Fin ((ProtocolGrid.schedule I.wire f).copies.count n))
    (t : Transcript) (c : Message) (k : ℕ) (cap : room A I f n h i ≤ k)
    {Y : Type} {s u : ℕ}
    (S : Transcript → Message → Message → Run Y (memory A n) k s)
    (Q : Transcript → Message → Message → Run (Opened I f n) (memory A n) k u)

local notation "P₀" => PublicTheorem.protocol I.wire f
local notation "C₀" => interpreter.circuit P₀ A n
local notation "R₀" => ExchangeGrammar.rule I.wire f
local notation "P₁" => run A I f n h i t c k cap
local notation "len₀" => ticks I f n h i + (s+u)
local notation "cap₀" => limit A I f n h i t c

def combined : Run (Opened I f n) (memory A n) k (len₀) :=
  SourceCircuit.schedule C₀ P₁ S Q none

def member : Prop := (t,c) ∈ ControllerBoundPadding.source n
  (HeavyPrefixWorkspace.tree C₀ (ProtocolGrid.schedule I.wire f) n R₀ (FreshParent.sourceCut I.wire f n h i))

def guarded : Run (Opened I f n) (memory A n) k (len₀) :=
  if member A I f n h i t c then combined A I f n h i t c k cap S Q
  else TrialSubspace.idle none

theorem within {v : Report} (out : Output (P₁).plan (ticks I f n h i) (some v)) :
    (record v.1).length + v.2.1.length + v.2.2.length ≤ cap₀ := by
  obtain ⟨hist,_,eq⟩ := out
  exact length_bound A I f n h i t c k cap hist eq

variable (impl : InstrumentReflection.Implementation (interpreter.circuit
      (PublicTheorem.protocol I.wire f) A n))
    (sign : Bool) (positive : 1 ≤ n) (small : Fin (memory A n))
    {Z : Type} [Fintype Z] (T : Transcript → Message → Message → Instrument Z (memory A n))

variable (hs : ∀ a (m v : Message), (record a).length + m.length + v.length ≤ limit A I f n h i t c →
      Discards (Function.Embedding.refl _) (S a m v) (T a m v))
    (hq : ∀ a (m v : Message), (record a).length + m.length + v.length ≤ limit A I f n h i t c →
      Exact (Function.Embedding.refl _) (Q a m v).plan u
        (HeavyFreshTrial.fresh I f (interpreter.circuit (PublicTheorem.protocol I.wire f) A n)
          (ExchangeGrammar.rule I.wire f) n i h impl sign positive small a m v))

include hs hq

theorem native_exact :
    Exact (Function.Embedding.refl _) (combined A I f n h i t c k cap S Q).plan (len₀)
      (TerminalLiftSource.native I f C₀ n h impl sign positive small T i t c) := by
  exact supported C₀ P₁ S Q none (J := T)
    (K := HeavyFreshTrial.fresh I f C₀ R₀ n i h impl sign positive small)
    (realizes P₀ A I f n h i t c k cap)
    (fun a m v out => hs a m v (within A I f n h i t c k cap out))
    (fun a m v out => hq a m v (within A I f n h i t c k cap out))

theorem trial_exact :
    Exact (Function.Embedding.refl _) (guarded A I f n h i t c k cap S Q).plan (len₀)
      (TerminalLiftSource.trial I f C₀ n h impl sign positive small T i t c) := by
  by_cases ok : member A I f n h i t c
  · rw [guarded,ite_eq_left ok,TerminalLiftSource.trial]
    split
    case isFalse bad => exact False.elim (bad ok)
    exact native_exact A I f n h i t c k cap S Q impl sign positive small T hs hq
  · rw [guarded,ite_eq_right ok,TerminalLiftSource.trial]
    split
    case isTrue good => exact False.elim (ok good)
    intro E
    simp only [TrialSubspace.idle,ResponseSamplerLocal.eval_constant]
    exact (TerminalLiftSource.halt_pull (d := memory A n) (none : Opened I f n) E).symm

end
end OwfCommit.ParentCircuit
