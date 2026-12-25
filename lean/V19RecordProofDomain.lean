import V19TargetProofCap
import V19TargetProofInputs
import V19RecordProofRequest
import V19ParentProof
import V19FiniteProofDomain
import V19TargetProofCalibration

namespace OwfCommit.V19RecordProofDomain

open V19UniformCollisionRegistration (Request)
open V19UniformSender (interpreter)
open V19PublicKey (Index)
open V19IndexedWireHash (Code)
open V19ResponderProofFlow (size message)
open V19ResponderProofRoutines (Domain source)
open V19TargetProofRequest (cutoff normal)
open V19TargetProofSchedule (Num)
open V19RecordProofRequest (Query cost pack)
open V19RecordProofGuard (Covers)
open V19FairTapeMachine (WidthCode)
open V19PadProofNormalize (Secure)
open V19TargetProofCalibration (input)
open V19TargetProofEnvelope (bound)

open scoped Classical
noncomputable section
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
attribute [local irreducible] V19Grid.schedule V19Abort.rule V19ParentProof.limit

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}
    (I : Index F) (f : FunctionFamily d) (q : ℕ+) (a : Request interpreter)

    {N : ℕ} (large : cutoff I f ≤ N)

abbrev copies (x : Domain I N) := (V19Grid.schedule I.wire f).copies.count (size x)
abbrev length (L : Domain I N → ℕ) (y : Query L (copies I f)) :=
  V19ParentProof.limit a.sender I f (size y.x) (normal I f _ (large.trans y.x.property))
    y.i y.t.val y.h.val

structure Bounds (L Z : Domain I N → ℕ) : Prop where
  cap : Num size message L
  mask : Num size message Z
  cover : ∀ x, Covers (source I f a large x) id (L x)
  enough : ∀ y : Query L (copies I f), length I f a large L y ≤ Z y.x
  small : ∀ x, Z x ≤ 2 ^ size x

include q in
theorem domain (hf : Secure f) (C : Code I) (W : WidthCode d) :
    ∃ M : ℕ, ∀ R : ℕ, M ≤ R → ∃ (good : cutoff I f ≤ R) (L Z : Domain I R → ℕ),
      Bounds I f a good L Z := by
  let n := cutoff I f
  obtain ⟨H,V⟩ := input I n C
  obtain ⟨L,A,cap⟩ := V19TargetProofCap.covers I f a n le_rfl hf C W
  obtain ⟨v,P⟩ := pack H V A (V19TargetProofInputs.data I f q a C W H V).copies
  have T := P.code
  have D : Num (cost size) v (length I f a le_rfl L) :=
    V19ParentProof.limit_code (f := f) (n := fun y => size y.x)
      (normal := fun y => normal I f _ y.x.property) (i := fun y => y.i)
      (t := fun y => y.t.val) (c := fun y => y.h.val)
      C W a.sender T.base.fit (T.base.get V) T.site T.history T.ctrl
  obtain ⟨Z,B,limited⟩ := bound Query.x H V T.base.fit D
  obtain ⟨m,small⟩ := V19FiniteProofDomain.later I C B
  refine ⟨max n m,?_⟩
  intro R ge
  have good : n ≤ R := (le_max_left _ _).trans ge
  let p : Domain I R → Domain I n := fun x => ⟨x.val,good.trans x.property⟩
  refine ⟨good,L ∘ p,Z ∘ p,⟨A.restrict p,B.restrict p,fun x => cap (p x),?_,?_⟩⟩
  · intro y
    exact limited ⟨p y.x,y.t,y.w,y.h,y.i⟩
  · intro x
    exact small (p x) (((le_max_right _ _).trans ge).trans x.property)

end
end OwfCommit.V19RecordProofDomain
