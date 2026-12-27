import OwfCommit.Recording.ResponseSampler.Cell

/-! Evaluate the chosen fingerprint after checking every encoded source row. -/
namespace OwfCommit.ResponseSamplerSelected

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmFlush WordAlgorithmGrowth WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticPacket (cat)
open HonestImplementationBits (len width)
open MeasuredProgramPlan (Plan Bounded)
open RoundSchedulePlan (bytes)
open VerifierInputList (Commands)
open VerifierInputLoad (gatesOf)
open WordAlgorithmPredicate (branch natLt)
open WordAlgorithmSum (numEq)
open GateArithmeticTable (source room)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
open ResponseSamplerLabel (Reading Seed code read)
open ResponseSamplerFingerprint (yes no)
open FiniteGateSet (basis)
open FairTapeMachine (WidthCode)
open PublicHashKey (Index)
open LengthNormalization (Secure)
open TargetReductionSchedule (Num)
open WordAlgorithmHistory (History)
open WordAlgorithmPredicate (natEq transfer)
open HonestImplementationBits (both)
open InteractiveHashing (decodeBits)
open HonestImplementationClassical (evaluate)
open UniformInverter (ClassicalCode)
open GateArithmeticTable (extended lift)
open WordAlgorithmGather (every)


open HeavyFreshTrial (Opened)
open HeavyValidOpenings (accepted index)
open ResponseSamplerCell (Value entry check data image)
open ResponseSamplerOption (byFlag)
open private OwfCommit.HeavyValidOpenings.valueAt from OwfCommit.Recording.HeavySources.ValidOpenings
open ProtectedMiss (sitesAt)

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
  let y := fun x => (ResponseSamplerCell.decode (n x) (a x)).get (valid x (i x))
  have h : ∀ x, ResponseSamplerCell.decode (n x) (a x) = some (y x) :=
    fun x => (Option.some_get _).symm
  obtain ⟨A,D⟩ := WordAlgorithmHistory.read (i := j) input T Z
  obtain ⟨idx,key⟩ := data (a := a) input N A D h
  have Y := image hf W input N key
  apply (yes (z := fun x => (y x).1) (y := fun x => f (n x) (y x).2)
    (g := g) input B G Y idx).output
  intro x
  have ok := valid x
  have atSlot : entry (n x) (sitesAt I f (n x)) (t x) (exactLen x) (i x) = some (y x) := h x
  simp only [same x,ResponseSamplerLabel.read,dite_eq_left (real x)]
  dsimp only [i] at atSlot
  simp only [Option.bind_some,id_eq,accepted,Option.any_some,decide_eq_true ok,ite_true,
    index,HeavyValidOpenings.image,OwfCommit.HeavyValidOpenings.valueAt,
    atSlot,Option.getD_some]

include same hf W input N B T Z G in
theorem selected :
    Computes r u (fun x => List.ofFn (code (n x) (b x)
      (read I f (n x) (b x) (z x) (g x) (some (v x))))) := by
  let count := fun x => sitesAt I f (n x)
  have M : Num r u count := numEq (WordAlgorithmHistory.sizeOfTrace input T) exactLen
  have valid := check exactLen input N M T
  apply branch input (WordAlgorithmPredicate.and input (natLt input Z M) valid)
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
    simp only [same y.val,ResponseSamplerLabel.read]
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
end OwfCommit.ResponseSamplerSelected
