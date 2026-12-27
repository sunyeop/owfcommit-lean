import OwfCommit.Recording.ResponseSampler.Copy
import OwfCommit.OneWayness.PooledInverterSynthesis
import OwfCommit.Binding.Reduction.UniformCollisionPublic

/-! A single selector tape chooses a copy for both the pre-key and post-key operations. -/
namespace OwfCommit.ResponseSamplerNested

open Filter NativeTargetHash
open PublicHashKey (Index)
open FairTapeMachine (Code append WidthCode)
open UniformInverter (backend)
open LengthPreservingHashRead (observe)
open scoped Classical ENNReal

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open ProverInstruments HeavyParentInstrument UniformCollision
open UniformCollisionBackend ResponseSamplerTrial
open PendingSelection (decodePosition)
open PermutationDecoder (binary)

open ResponseSamplerBranch
open PrivateStopping (Recording)
open UniformCollisionPublic (compile start respond)
open NativeSenderOpening (Circuit)
open PooledInverterInstrument (Component Repetition)
open PooledInverterSynthesis (Tape decode rank_eq)
open private OwfCommit.PooledInverterSynthesis.split from OwfCommit.OneWayness.PooledInverterSynthesis
open private OwfCommit.UniformCollisionPublic.choose from OwfCommit.Binding.Reduction.UniformCollisionPublic

variable {d : ℕ → ℕ} {F : Family} (I : Index F) (f : FunctionFamily d)
private abbrev S := ProtocolGrid.schedule I.wire f

variable (C : Circuit) (R : PublicStop.Rule) (n w : ℕ) (D : Component I f n → Recording C)
    (slots : (c : Component I f n) → (D c).Memory → PreKeyRecorder.Lists F (S I f) n (2^w))
    (dummy : Bits (F.width n)) (L : InstrumentReflection.Implementation C) (negate : Bool)
    (positive : 1 ≤ n) (blank : Fin C.memory) (feed : Choose F n)

private abbrev pos (c : Component I f n) (j : Repetition I f n) :=
  MarkedDecomposition.componentCopies (S I f) n c j

def atCopy (c : Component I f n) (j : Repetition I f n)
    (tape : KeyInjection.Tape (S I f) n) (slot : Bits w) :=
  ResponseSamplerCopy.fixed I f (D c) R n (pos I f n c j) w
    (OwfCommit.UniformCollisionPublic.choose I f C n w D slots c)
    (PrivateStopping.componentActive (S I f) n c) (slots c) dummy
    (UniformCollisionReadout.terminalCode I f C R n (pos I f n c j) L negate positive blank)
    feed tape slot

variable {X : Type}

theorem splitDraw {a b : ℕ} (K : Bits a → Bits b → PMF X) :
    ((PMF.uniformOfFintype (Bits a)).bind fun u =>
      (PMF.uniformOfFintype (Bits b)).bind (K u)) =
    (PMF.uniformOfFintype (Bits (a+b))).bind fun v =>
      K (TwoPhaseCommitment.splitTape _ _ v).1 (TwoPhaseCommitment.splitTape _ _ v).2 := by
  let e := TwoPhaseCommitment.splitTape a b
  change _ = (PMF.uniformOfFintype _).bind ((fun p => K p.1 p.2) ∘ e)
  rw [← PMF.bind_map,PermutationDecoder.map_uniform e,NativeTape.Reader.uniform_pair,PMF.bind_bind]
  simp only [PMF.bind_map,Function.comp_def]

abbrev selector (m : ℕ) (bits : Bits (Nat.clog 2 m)) := decodePosition m (binary _ bits)

private theorem gather (Y : PMF X)
    (K : Component I f n → Repetition I f n → PMF X) :
    ((PMF.uniformOfFintype _).bind fun a =>
      (selector ((S I f).componentsPred n+1) a).elim Y (fun c =>
        (PMF.uniformOfFintype _).bind fun b =>
          (selector ((S I f).repetitionsPred n+1) b).elim Y (K c))) =
    (PMF.uniformOfFintype (Tape I f n)).bind fun t =>
      (decode I f n t).elim Y (fun p => K p.1 p.2) := by
  let M (a b) := ((selector ((S I f).componentsPred n+1) a).bind fun c =>
    (selector ((S I f).repetitionsPred n+1) b).map (c,·)).elim Y (fun p => K p.1 p.2)
  have fact (t : Tape I f n) :
      (decode I f n t).elim Y (fun p => K p.1 p.2) =
      M (TwoPhaseCommitment.splitTape _ _ t).1 (TwoPhaseCommitment.splitTape _ _ t).2 := by
    simp only [decode,rank_eq,OwfCommit.PooledInverterSynthesis.split,M,selector]
    rfl
  simp_rw [fact]
  erw [← splitDraw M]
  apply congrArg (PMF.bind _)
  funext a
  unfold M
  cases selector ((S I f).componentsPred n+1) a with
  | none => simp
  | some c =>
    simp only [Option.elim_some,Option.bind_some]
    apply congrArg (PMF.bind _)
    funext b
    cases selector ((S I f).repetitionsPred n+1) b <;> rfl

theorem nested :
    joint (compile I f C R n w D slots dummy L negate positive blank) feed =
      (PMF.uniformOfFintype (Tape I f n)).bind fun t =>
        (decode I f n t).elim (PMF.pure none) fun p =>
          (PMF.uniformOfFintype (KeyInjection.Tape (S I f) n)).bind fun tape =>
            (PMF.uniformOfFintype (Bits w)).bind fun slot =>
              ((atCopy I f C R n w D slots dummy L negate positive blank feed
                p.1 p.2 tape slot).run C.initial).map Prod.fst := by
  let K := fun c j =>
    (PMF.uniformOfFintype (KeyInjection.Tape (S I f) n)).bind fun tape =>
      (PMF.uniformOfFintype (Bits w)).bind fun slot =>
        ((atCopy I f C R n w D slots dummy L negate positive blank feed
          c j tape slot).run C.initial).map Prod.fst
  rw [joint_eq,← gather I f n (PMF.pure none) K]
  unfold K
  let i := pos I f n
  let u := OwfCommit.UniformCollisionPublic.choose I f C n w D slots
  let a := PrivateStopping.componentActive (S I f) n
  let first := fun c j => copyFirst (D c) n R I f (i c j) w (u c) (a c) (slots c) dummy
  let second := fun c j => copySecond (D c) n R I f (i c j) w (u c) (a c) (slots c)
    (UniformCollisionReadout.terminalCode I f C R n (i c j) L negate positive blank)
  let left := fun c => paddedFirst (F := F) (n := n) dummy (first c)
  let right := fun c key x => paddedSecond (F := F) (n := n) fun j => second c j key x
  have outer := ResponseSamplerBranch.padded (F := F) (n := n) C.initial dummy left right feed
  refine outer.trans ?_
  apply congrArg (PMF.bind _)
  funext t
  change (selector ((S I f).componentsPred n+1) t).elim _ _ = _
  cases selector ((S I f).componentsPred n+1) t with
  | none => rfl
  | some c =>
    refine (ResponseSamplerBranch.padded (F := F) (n := n) C.initial dummy
      (first c) (second c) feed).trans ?_
    apply congrArg (PMF.bind _)
    funext b
    change (selector ((S I f).repetitionsPred n+1) b).elim _ _ = _
    cases selector ((S I f).repetitionsPred n+1) b with
    | none => rfl
    | some j =>
      exact ResponseSamplerCopy.copy I f (D c) R n (i c j) w (u c) (a c) (slots c) dummy
        (UniformCollisionReadout.terminalCode I f C R n (i c j) L negate positive blank) feed

end
end OwfCommit.ResponseSamplerNested
