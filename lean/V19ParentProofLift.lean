import V19ParentProofBind
import V19FlowProofExtendCode

/-! The sender-only parent controller runs on the same memory as
the estimator. The extra slots remain blank through the mask exchange. -/
namespace OwfCommit.V19ParentProofLift

open ClassicalInteraction Matrix V19MotionProof V19GaugeProof
open V19HeavyParentInstrument NativeSenderOpening V19PublicKey
open V19ResponderProofEmbed (Realizes)
open V19SourceDeviceProof (Discards)
open V19UniformSender (memory interpreter width)
open V19HeavyFreshTrial (Opened)
open V19RoutineProofTrace (record)
open V19ParentProof (room run member ticks limit Report within supported)
open V19SlotProofValid (size start)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] V19Grid.schedule V19MotionProof.ipull
  V19HeavyFreshTrial.fresh V19HeavyParentInstrument.atCopy

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}
    (A : V19UniformSender.Program) (I : Index F) (f : FunctionFamily d) (n : ℕ)
    (h : (V19Grid.schedule I.wire f).normal n = true)
    (i : Fin ((V19Grid.schedule I.wire f).copies.count n))
    (t : Transcript) (c : Message) (k : ℕ) (cap : room A I f n h i ≤ k) (j g : ℕ)

local notation "P₀" => V19PublicTheorem.protocol I.wire f
local notation "C₀" => interpreter.circuit P₀ A n
local notation "R₀" => V19Abort.rule I.wire f
local notation "e₀" => start (p := width A n) rfl j g
local notation "D₀" => size (width A n) j g
local notation "P₁" => run A I f n h i t c k cap

def parent : Run (Option Report) D₀ k (ticks I f n h i) :=
  ⟨V19FlowProofExtend.extend j g (P₁).plan,V19FlowProofExtend.bounded j g _ (P₁).bound⟩

local notation "P₂" => parent A I f n h i t c k cap j g

theorem lifted :
    Realizes e₀ (P₂).plan (ticks I f n h i)
      (atCopy I f C₀ n h i (some (t,c))) := by
  intro E
  exact (V19FlowProofExtend.eval_extend j g (P₁).plan (ticks I f n h i) E).trans
    (V19ParentProof.realizes P₀ A I f n h i t c k cap (fun v => (E v).submatrix e₀ e₀))

variable {Y : Type} {s u : ℕ}
    (S : Transcript → Message → Message → Run Y (size (width A n) j g) k s)
    (Q : Transcript → Message → Message → Run (Opened I f n) (size (width A n) j g) k u)

local notation "len₀" => ticks I f n h i + (s+u)

def combined : Run (Opened I f n) D₀ k (len₀) :=
  V19SourceDeviceProof.schedule C₀ P₂ S Q none

def guarded : Run (Opened I f n) D₀ k (len₀) :=
  if member A I f n h i t c then combined A I f n h i t c k cap j g S Q
  else V19GaugeProof.idle none

variable (impl : V19InstrumentReflection.Implementation (interpreter.circuit
      (V19PublicTheorem.protocol I.wire f) A n))
    (sign : Bool) (positive : 1 ≤ n) (small : Fin (memory A n))
    {Z : Type} [Fintype Z] (T : Transcript → Message → Message → Instrument Z (memory A n))

variable (hs : ∀ a (m v : Message), (record a).length + m.length + v.length ≤ limit A I f n h i t c →
      Discards (start (p := width A n) rfl j g) (S a m v) (T a m v))
    (hq : ∀ a (m v : Message), (record a).length + m.length + v.length ≤ limit A I f n h i t c →
      Exact (start (p := width A n) rfl j g) (Q a m v).plan u
        (V19HeavyFreshTrial.fresh I f (interpreter.circuit (V19PublicTheorem.protocol I.wire f) A n)
          (V19Abort.rule I.wire f) n i h impl sign positive small a m v))

include hs hq

theorem native_exact :
    Exact e₀ (combined A I f n h i t c k cap j g S Q).plan (len₀)
      (V19EndLiftProofSource.native I f C₀ n h impl sign positive small T i t c) := by
  exact supported C₀ P₂ S Q none (J := T)
    (K := V19HeavyFreshTrial.fresh I f C₀ R₀ n i h impl sign positive small)
    (lifted A I f n h i t c k cap j g)
    (fun a m v out => hs a m v (within A I f n h i t c k cap (v := (a,m,v)) out))
    (fun a m v out => hq a m v (within A I f n h i t c k cap (v := (a,m,v)) out))

theorem trial_exact :
    Exact e₀ (guarded A I f n h i t c k cap j g S Q).plan (len₀)
      (V19EndLiftProofSource.trial I f C₀ n h impl sign positive small T i t c) := by
  by_cases ok : member A I f n h i t c
  · rw [guarded,ite_eq_left ok,V19EndLiftProofSource.trial]
    split
    case isFalse bad => exact False.elim (bad ok)
    exact native_exact A I f n h i t c k cap j g S Q impl sign positive small T hs hq
  · rw [guarded,ite_eq_right ok,V19EndLiftProofSource.trial]
    split
    case isTrue good => exact False.elim (ok good)
    intro E
    simp only [V19GaugeProof.idle,V19ResponderProofLocal.eval_constant]
    exact (V19EndLiftProofSource.halt_pull (d := memory A n) (none : Opened I f n)
      (fun y => (E y).submatrix e₀ e₀)).symm

end
end OwfCommit.V19ParentProofLift
