import V19SourceDeviceProofLimit
import V19SourceDeviceProofNative

/-! Both terminal consumers have a two-step reset following the paired
read. The abort before a parsed row keeps the sender intact for a source
call and uses the terminal reset for a root call. -/
namespace OwfCommit.V19SourceDeviceProof
open ClassicalInteraction V19PublicKey V19IndexedWireHash
open V19EndProofModel (Position protocol sender)
open V19EndProofEffects (obs)
open V19EndProofDilation (implementation)
open V19MotionProof (Exact ipull)
open V19GaugeProof (Run idle changeLabel eval_changeLabel)
open V19FlowProofPlan (eval)
open V19EndLiftProofSource (resets_read)
open V19FairTapeMachine (WidthCode)
open V19UniformSender (Program width memory)
open V19HeavyFreshTrial (Opened)
open private OwfCommit.V19ReadInstrument.reject OwfCommit.V19ReadInstrument.terminalLabel from V19ReadInstrument
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 2500
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] V19Grid.schedule V19MotionProof.ipull
  V19HeavyFreshTrial.encode V19UnlistedOpening.publicWord V19SourceDeviceProof.six

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (H : Program) (x : Request I f) (L : ℕ)

local notation "A₀" => V19Grid.schedule I.wire f
local notation "C₀" => sender I f H x.n
local notation "R₀" => V19Abort.rule I.wire f
local notation "U₀" => implementation (protocol I f) H x.n
local notation "B₀" => (V19InstrumentReflection.ofUnitary C₀ (protocol I f) x.n (pos H x)
    x.sign ((U₀).implement x.t x.c) ((U₀).initialized x.t x.c)).gates
local notation "size" => (V19RoutineProofTrace.record x.t).length + x.c.length

def parsed := V19SecondReadout.parse A₀ R₀ C₀ x.n x.i (pos H x)

abbrev Available := {_D : Second I f H x.n x.i (pos H x) // size ≤ L}

def candidate : Option (Available H x L) :=
  if h : size ≤ L then (parsed H x).map (fun D => ⟨D,h⟩) else none

variable {k : ℕ} (fit : width H x.n ≤ k)
    (cap : limit hf C W H x.n x.i.val L ≤ k)
    (h : (V19Grid.schedule I.wire f).normal x.n = true) (positive : 1 ≤ x.n)

def base (D : Available H x L) :=
  six hf C W H ⟨x,D.val⟩ ((within hf C W H ⟨x,D.val⟩ L D.property).trans cap)

def sourceRead (normal : (V19Grid.schedule I.wire f).normal x.n = true)
    (posn : 1 ≤ x.n) (z : Fin (memory H x.n)) (o : Option (Available H x L)) :
    Run (Opened I f x.n) (memory H x.n) k 8 :=
  o.elim (idle none) fun D =>
    changeLabel (erased (base hf C W H x L cap D) z fit) (outcome H (pos H x) D.val normal posn)

def rootRead (o : Option (Available H x L)) :
    Run (Option (Bits (F.width x.n))) (memory H x.n) k 8 :=
  let Q : Run (Option (Bits (F.width x.n))) (memory H x.n) k 6 :=
    o.elim (idle none) fun D =>
      changeLabel (base hf C W H x L cap D) (wordOf (V19UnlistedOpening.publicWord D.val positive))
  erased Q 0 fit

def sourceLast (z : Fin (memory H x.n)) : Run (Opened I f x.n) (memory H x.n) k 8 :=
  sourceRead hf C W H x L fit cap h positive z (candidate H x L)

def rootLast := rootRead hf C W H x L fit cap positive (candidate H x L)

theorem source_exact (z : Fin (memory H x.n)) (short : size ≤ L) :
    Exact (Function.Embedding.refl _) (sourceLast hf C W H x L fit cap h positive z).plan 8
      (V19HeavyFreshTrial.terminal I f C₀ R₀ x.n x.i h U₀ x.sign positive z x.tape x.t x.c) := by
  unfold sourceLast sourceRead candidate V19HeavyFreshTrial.terminal V19HeavyWitnessInstrument.native
  dsimp only
  rw [dite_eq_left short]
  cases eq : parsed H x with
  | none =>
    unfold parsed pos at eq
    rw [eq]
    dsimp only [Option.map_none,Option.map_some,Option.elim_none,Option.elim_some]
    intro A
    erw [V19MotionProof.ipull_readout,V19EndLiftProofSource.halt_pull]
    simp only [Function.comp_apply,V19HeavyWitnessInstrument.decode,V19HeavyFreshTrial.encode,Option.map_none]
    exact V19ResponderProofLocal.eval_constant (k := k) none 8 [] A
  | some D =>
    unfold parsed pos at eq
    rw [eq]
    dsimp only [Option.map_none,Option.map_some,Option.elim_none,Option.elim_some]
    intro A
    let q : Case I f H := ⟨x,D⟩
    let m := (within hf C W H q L short).trans cap
    refine Eq.trans ?_ (witness_pull H (pos H x) D B₀ h positive z A)
    exact (eval_changeLabel (erased (six hf C W H q m) z fit)
      (outcome H (pos H x) D h positive) A).trans (six_exact hf C W H q m fit z _)

theorem reject_test {m : ℕ} {Y : Type} [Fintype Y] (z : Fin m)
    (test : Option Y → Bool) (h : test none = false) :
    ipull ((OwfCommit.V19ReadInstrument.reject none m).asInstrument z) (obs test) = 0 := by
  let R := OwfCommit.V19ReadInstrument.reject (none : Option Y) m
  have eq : ipull (R.asInstrument z) (obs test) =
      ∑ y, if test y then R.effect y else 0 := by
    unfold ipull
    apply Finset.sum_congr rfl
    intro y _
    cases e : test y
    · simp [obs,e]
    · simpa only [obs,e,ite_true,Matrix.mul_one] using R.asInstrument_effect z y
  rw [eq,Fintype.sum_option]
  simp [h,V19ReadInstrument.Read.effect,R,OwfCommit.V19ReadInstrument.reject]

theorem root_exact (short : size ≤ L) :
    Exact (Function.Embedding.refl _) (rootLast hf C W H x L fit cap positive).plan 8
      (V19TrialDilation.nativeTerminal I f C₀ R₀ x.n x.i U₀ x.sign positive x.tape x.t x.c) := by
  unfold rootLast rootRead candidate V19TrialDilation.nativeTerminal V19ReadInstrument.native
    V19ReadInstrument.nativeReport
  dsimp only
  rw [dite_eq_left short]
  cases eq : parsed H x with
  | none =>
    unfold parsed pos at eq
    rw [eq]
    dsimp only [Option.map_none,Option.map_some,Option.elim_none,Option.elim_some]
    refine erased_exact _ _ _ _ (resets_read _ _) none ?_
    intro test h
    refine Eq.trans ?_ (reject_test (m := memory H x.n) 0 test h).symm
    change eval (V19ResponderProofLocal.constant (k := k) (d := memory H x.n) none) 6 [] (obs test) = _
    rw [V19ResponderProofLocal.eval_constant]
    simp [obs,h]
  | some D =>
    unfold parsed pos at eq
    rw [eq]
    dsimp only [Option.map_none,Option.map_some,Option.elim_none,Option.elim_some]
    refine erased_exact _ _ _ _ (resets_read _ _) none ?_
    intro test e
    let q : Case I f H := ⟨x,D⟩
    let m := (within hf C W H q L short).trans cap
    let Y := V19UnlistedOpening.publicWord D positive
    have raw : OwfCommit.V19ReadInstrument.terminalLabel (F := F) x.n (fun _ => true) Y = Y := by
      unfold OwfCommit.V19ReadInstrument.terminalLabel
      cases Y <;> rfl
    rw [raw]
    refine (eval_changeLabel (six hf C W H q m) (wordOf Y) (obs test)).trans ?_
    refine (six_correct hf C W H q m 0 (test ∘ wordOf Y) e).trans ?_
    exact word_pull H (pos H x) D B₀ positive 0 test e

end
end OwfCommit.V19SourceDeviceProof
