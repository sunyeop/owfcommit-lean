import V19ResponderProofCell

/-! Evaluate the chosen fingerprint after checking every encoded source row. -/
namespace OwfCommit.V19ResponderProofSelected

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofFlush V19RoutineProofGrowth V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofPacket (cat)
open V19HonestProofBits (len width)
open V19FlowProofPlan (Plan Bounded)
open V19ScheduleProofPlan (bytes)
open V19DecodeProofList (Commands)
open V19DecodeProofLoad (gatesOf)
open V19RoutineProofPredicate (branch natLt)
open V19RoutineProofSum (numEq)
open V19CircuitProofTable (source room)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
open V19ResponderProofLabel (Reading Seed code read)
open V19ResponderProofFingerprint (yes no)
open V19FiniteGateSet (basis)
open V19FairTapeMachine (WidthCode)
open V19PublicKey (Index)
open V19PadProofNormalize (Secure)
open V19TargetProofSchedule (Num)
open V19RoutineProofHistory (History)
open V19RoutineProofPredicate (natEq transfer)
open V19HonestProofBits (both)
open InteractiveHashing (decodeBits)
open V19HonestProofClassical (evaluate)
open V19UniformInverter (ClassicalCode)
open V19CircuitProofTable (extended lift)
open V19RoutineProofGather (every)


open V19HeavyFreshTrial (Opened)
open V19HeavyValidOpenings (accepted index)
open V19ResponderProofCell (Value entry check data image)
open V19ResponderProofOption (byFlag)
open private OwfCommit.V19HeavyValidOpenings.valueAt from V19HeavyValidOpenings
open V19ProtectedMiss (sitesAt)

variable {X : Type} {r n b padded : X → ℕ} {u : X → Word}
    {d : ℕ → ℕ} {f : FunctionFamily d} {F : NativeTargetHash.Family} {I : Index F}
    {t : X → Transcript} {z : ∀ x, Fin (padded x)} {g : ∀ x, Seed (d (n x)) (b x)}
    {v : ∀ x, Opened I f (n x)}
    (exactLen : ∀ x, (t x).length = sitesAt I f (n x))
    (same : ∀ x, v x = some (entry (n x) (sitesAt I f (n x)) (t x) (exactLen x)))
    (hf : Secure f) (W : WidthCode d) (input : Fits r u) (N : Num r u n) (B : Num r u b)
    (T : History r u t) (Z : Num r u (fun x => (z x).val))
    (G : Computes r u (fun x => List.ofFn ((basis _).symm (g x))))

include same hf W input N B T Z G in
theorem success (real : ∀ x, (z x).val < sitesAt I f (n x))
    (valid : ∀ x i, (entry (n x) (sitesAt I f (n x)) (t x) (exactLen x) i).isSome = true) :
    Computes r u (fun x => List.ofFn (code (n x) (b x)
      (read I f (n x) (b x) (z x) (g x) (some (v x))))) := by
  let i := fun x => (⟨(z x).val,real x⟩ : Fin (sitesAt I f (n x)))
  let j := fun x => Fin.cast (exactLen x).symm (i x)
  let a := fun x => (t x).get (j x)
  let y := fun x => (V19ResponderProofCell.decode (n x) (a x)).get (valid x (i x))
  have h : ∀ x, V19ResponderProofCell.decode (n x) (a x) = some (y x) :=
    fun x => (Option.some_get _).symm
  obtain ⟨A,D⟩ := V19RoutineProofHistory.read (i := j) input T Z
  obtain ⟨idx,key⟩ := data (a := a) input N A D h
  have Y := image hf W input N key
  apply (yes (z := fun x => (y x).1) (y := fun x => f (n x) (y x).2)
    (g := g) input B G Y idx).output
  intro x
  have ok := valid x
  have atSlot : entry (n x) (sitesAt I f (n x)) (t x) (exactLen x) (i x) = some (y x) := h x
  simp only [same x,V19ResponderProofLabel.read,dite_eq_left (real x)]
  dsimp only [i] at atSlot
  simp only [Option.bind_some,id_eq,accepted,Option.any_some,decide_eq_true ok,ite_true,
    index,V19HeavyValidOpenings.image,OwfCommit.V19HeavyValidOpenings.valueAt,
    atSlot,Option.getD_some]

include same hf W input N B T Z G in
theorem selected :
    Computes r u (fun x => List.ofFn (code (n x) (b x)
      (read I f (n x) (b x) (z x) (g x) (some (v x))))) := by
  let count := fun x => sitesAt I f (n x)
  have M : Num r u count := numEq (V19RoutineProofHistory.sizeOfTrace input T) exactLen
  have valid := check exactLen input N M T
  apply branch input (V19RoutineProofPredicate.and input (natLt input Z M) valid)
  · let a := fun x : {x // (z x).val < count x ∧
      ∀ i, (entry (n x) (count x) (t x) (exactLen x) i).isSome = true} => x.val
    exact success (I := I) (v := fun y => v (a y)) (t := fun y => t (a y))
      (z := fun y => z (a y)) (g := fun y => g (a y)) (fun y => exactLen (a y))
      (fun y => same (a y)) hf W (input.restrict a) (N.restrict a) (B.restrict a)
      (T.restrict a) (Z.restrict a) (G.restrict a) (fun y => y.property.1) (fun y => y.property.2)
  · let a := fun x : {x // ¬ ((z x).val < count x ∧
      ∀ i, (entry (n x) (count x) (t x) (exactLen x) i).isSome = true)} => x.val
    apply (no (input.restrict a) (N.restrict a) (B.restrict a)).output
    intro y
    dsimp only
    simp only [same y.val,V19ResponderProofLabel.read]
    split
    · rename_i real
      have bad : accepted I f (n y.val)
          (some (entry (n y.val) (sitesAt I f (n y.val)) (t y.val) (exactLen y.val))) = false := by
        simp only [accepted,Option.any_some]
        exact decide_eq_false (fun h => y.property ⟨real,h⟩)
      simp only [Option.bind_some,id_eq,bad,Bool.false_eq_true,ite_false]
      rfl
    · rfl

end
end OwfCommit.V19ResponderProofSelected
