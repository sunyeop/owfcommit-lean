import OwfCommit.Extraction.CandidateCheck.Allowed
import OwfCommit.Recording.ResponseSampler.Selected
import OwfCommit.Recording.Controller.Codec

/-! Read-out codes on complete physical rows, including malformed
cells. An invalid row cannot produce a successful answer. -/

namespace OwfCommit.CandidateCheck
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin
open WordAlgorithmFlush WordAlgorithmRelease WordAlgorithmSlice
open WordAlgorithmHistory (History)
open TargetReductionSchedule (Num)
open FairTapeMachine (WidthCode)
open LengthNormalization (Secure)
open PublicHashKey (Index)
open GateArithmeticPacket (cat)
open FiniteGateSet (basis)
open InteractiveHashing NativeIHSource
open ResponseSamplerLabel (Seed code)
open RecorderControllerSetup (installed)
open HeavyFreshTrial (Opened)
open ProtectedMiss (sitesAt indicesAt)
open ResponseSamplerCell (entry)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 450000
set_option maxRecDepth 3000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ProtocolGrid.schedule
open private OwfCommit.TreeSourceExtraction.join_wire from OwfCommit.Extraction.TreeSourceExtraction
open private OwfCommit.HeavyValidOpenings.valueAt from OwfCommit.Recording.HeavySources.ValidOpenings


open HeavyValidOpenings (index accepted image)
open RecorderControllerCodec (cell)
open ResponseSamplerOption (byFlag)
open WordAlgorithmPredicate (branch)
open ResponseSamplerFingerprint (no)
open WordAlgorithmBit (uniformBits)

variable {X : Type} {r n a b : X → ℕ} {u : X → Word}
    {d : ℕ → ℕ} {f : FunctionFamily d} {F : NativeTargetHash.Family} {I : Index F}
    {normal : ∀ x, (ProtocolGrid.schedule I.wire f).normal (n x) = true} {sign : X → Bool}
    (G : ∀ x, RootScheduledSetup.Parameters I f (n x) (normal x) (sign x) (a x))
    (c : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).componentsPred (n x)+1))
    (j : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred (n x)+1))
    (p : ∀ x, Choice (installed (G x) (b x)).T (sitesAt I f (n x))
      (installed (G x) (b x)).padded)
    (τ : ∀ x, PublicTranscript (TreeSourceExtraction.pivots (n x) (d (n x)))
      (ThresholdParameters.output (n x) 0))

    {s : ∀ x, Fin (installed (G x) (b x)).padded}
    {g : ∀ x, Seed (d (n x)) (b x)} {v : ∀ x, Opened I f (n x)}
    {t : X → Transcript}
    (exactLen : ∀ x, (t x).length = sitesAt I f (n x))
    (same : ∀ x, v x = some (entry (n x) (sitesAt I f (n x)) (t x) (exactLen x)))
    (hf : Secure f) (K : IndexedWireHash.Code I) (W : WidthCode d)
    (input : Fits r u) (N : Num r u n) (C : Num r u (fun x => (c x).val))
    (P : Num r u (fun x => (p x).site.val)) (T : History r u t)
    (R : History r u (fun x => encodeFrom 0 (τ x)))

theorem validity (input : Fits r u) (N : Num r u n) (T : History r u t)
    (exactLen : ∀ x, (t x).length = sitesAt I f (n x)) :
    WordAlgorithmPredicate.Checks r u (fun x =>
      ∀ i, (entry (n x) (sitesAt I f (n x)) (t x) (exactLen x) i).isSome = true) :=
  ResponseSamplerCell.check exactLen input N
    (WordAlgorithmSum.numEq (WordAlgorithmHistory.sizeOfTrace input T) exactLen) T

local notation "value" => (fun x =>
  OwfCommit.HeavyValidOpenings.valueAt I f (n x) (v x) (p x).site)

include same hf W input N P T in
theorem valid_fields
    (all : ∀ x i, (entry (n x) (sitesAt I f (n x)) (t x) (exactLen x) i).isSome = true) :
    Computes r u (fun x =>
      List.ofFn ((basis (ThresholdParameters.output (n x) 0)).symm (index I f (n x) (v x) (p x).site))) ∧
    Computes r u (fun x => List.ofFn ((value) x).2) ∧
    Computes r u (fun x => List.ofFn (image I f (n x) (v x) (p x).site)) := by
  let k := fun x => Fin.cast (exactLen x).symm (p x).site
  let row := fun x => (t x).get (k x)
  have ok (x) : ResponseSamplerCell.decode (n x) (row x) = some ((value) x) := by
    have h := all x (p x).site
    change entry (n x) (sitesAt I f (n x)) (t x) (exactLen x) (p x).site = _
    simp only [OwfCommit.HeavyValidOpenings.valueAt,same x,Option.bind_some]
    rw [← Option.some_get h,Option.getD_some]
  obtain ⟨U,V⟩ := WordAlgorithmHistory.read (i := k) input T P
  obtain ⟨Z,Y⟩ := ResponseSamplerCell.data (a := row) input N U V ok
  exact ⟨Z,Y,ResponseSamplerCell.image hf W input N Y⟩

include same hf K W input N C P T R in
theorem checkedRead_code (B : Num r u b) (Z : Num r u (fun x => (s x).val))
    (Gbits : Computes r u (fun x => List.ofFn ((basis _).symm (g x)))) :
    Computes r u (fun x => List.ofFn (code (n x) (b x)
      (checkedRead (G x) (b x) (c x) (j x) (p x) (τ x) (s x) (g x) (some (v x))))) := by
  let count := fun x => sitesAt I f (n x)
  have valid := validity (I := I) (f := f) (t := t) input N T exactLen
  have raw := ResponseSamplerSelected.selected (I := I) (v := v) (t := t)
    (z := s) (g := g) exactLen same hf W input N B T Z Gbits
  apply branch input valid
  · let a' := fun x : {x // ∀ i,
        (entry (n x) (count x) (t x) (exactLen x) i).isSome = true} => x.val
    have fit := input.restrict a'
    obtain ⟨idx,_,y⟩ := valid_fields (b := fun i => b (a' i))
      (fun i => G (a' i)) (fun i => p (a' i)) (v := fun i => v (a' i)) (t := fun i => t (a' i))
      (fun i => exactLen (a' i)) (fun i => same (a' i)) hf W fit (N.restrict a')
      (P.restrict a') (T.restrict a') (fun i => i.property)
    have allowed' := allowed_code (b := fun i => b (a' i))
      (fun i => G (a' i)) (fun i => c (a' i)) (fun i => j (a' i))
      (fun i => τ (a' i)) K fit (N.restrict a') (C.restrict a') (R.restrict a')
      (fun i => index I f (n (a' i)) (v (a' i)) (p (a' i)).site)
      (fun i => image I f (n (a' i)) (v (a' i)) (p (a' i)).site) idx y
    apply (WordAlgorithmBit.byBit fit allowed' (raw.restrict a')
      (no fit (N.restrict a') (B.restrict a'))).output
    intro i
    dsimp only [a']
    rw [coarse]
    simp only [Option.bind_some,id_eq]
    split <;> rfl
  · let a' := fun x : {x // ¬ ∀ i,
        (entry (n x) (count x) (t x) (exactLen x) i).isSome = true} => x.val
    apply (no (input.restrict a') (N.restrict a') (B.restrict a')).output
    intro i
    dsimp only
    have bad := i.property
    unfold count at bad
    rw [same i.val,checkedRead]
    have off : accepted I f (n i.val)
        (some (entry (n i.val) (sitesAt I f (n i.val)) (t i.val) (exactLen i.val))) = false := by
      simp only [accepted,Option.any_some]
      exact decide_eq_false bad
    split
    · simp only [verifiedLabel,Option.bind_some,id_eq,off,Bool.false_and,
        Bool.false_eq_true,ite_false]
      rfl
    · rfl

include same hf K W input N C P T R in
theorem fullAnswer_code
    (target : ∀ x, Bits (ThresholdParameters.output (n x) 0 + TreeSourceExtraction.pivots (n x) (d (n x))))
    (Target : Computes r u (fun x => List.ofFn (target x))) :
    Computes r u (fun x => List.ofFn (cell (fullAnswer (G x) (b x) (c x)
      (j x) (p x) (τ x) (target x) (some (v x))))) := by
  let count := fun x => sitesAt I f (n x)
  have valid := validity (I := I) (f := f) (t := t) input N T exactLen
  have off : Computes r u (fun x => List.ofFn (cell (none : Option (Bits (n x))))) := by
    apply (uniformBits input (plus input N (number input 1)) false).output
    intro x
    exact (List.ofFn_const _ false).symm
  apply branch input valid
  · let a' := fun x : {x // ∀ i,
        (entry (n x) (count x) (t x) (exactLen x) i).isSome = true} => x.val
    have fit := input.restrict a'
    obtain ⟨idx,key,y⟩ := valid_fields (b := fun i => b (a' i))
      (fun i => G (a' i)) (fun i => p (a' i)) (v := fun i => v (a' i)) (t := fun i => t (a' i))
      (fun i => exactLen (a' i)) (fun i => same (a' i)) hf W fit (N.restrict a')
      (P.restrict a') (T.restrict a') (fun i => i.property)
    have allowed' := allowed_code (b := fun i => b (a' i))
      (fun i => G (a' i)) (fun i => c (a' i)) (fun i => j (a' i))
      (fun i => τ (a' i)) K fit (N.restrict a') (C.restrict a') (R.restrict a')
      (fun i => index I f (n (a' i)) (v (a' i)) (p (a' i)).site)
      (fun i => image I f (n (a' i)) (v (a' i)) (p (a' i)).site) idx y

    let ix := fun i => (OperationalPooledCHV.program
      ((((G (a' i)).setup (b (a' i))).input (b (a' i))).native) (c (a' i))
        (j (a' i)) (PMF.pure (0 : Fin 1))).index
    let z := fun i => index I f (n (a' i)) (v (a' i)) (p (a' i)).site
    have code' : Computes (fun i => r (a' i)) (fun i => u (a' i))
        (fun i => List.ofFn (ix i (z i))) := by
      apply idx.output
      intro i
      rw [show basis (ThresholdParameters.output (n (a' i)) 0) = PermutationDecoder.binary _ from NPFastBinary.binary_eq _]
      rfl

    have test := TrialWireFinalTarget.selected ix (fun i => τ (a' i))
      (fun i => target (a' i)) fit (R.restrict a') (Target.restrict a') z code'
    have yes := HonestImplementationBits.both fit allowed' test
    apply (WordAlgorithmBit.byBit fit yes (cat fit (literal fit [true]) key) (off.restrict a')).output
    intro i
    dsimp only [ix,z,a']
    have acc : accepted I f (n i.val) (v i.val) = true := by
      rw [same i.val]
      simp only [accepted,Option.any_some]
      exact decide_eq_true i.property
    simp only [fullAnswer,verifiedLabel,Option.bind_some,id_eq,acc,Bool.true_and]
    split
    · simp [cell,List.ofFn_succ]
    · rfl
  · let a' := fun x : {x // ¬ ∀ i,
        (entry (n x) (count x) (t x) (exactLen x) i).isSome = true} => x.val
    apply (off.restrict a').output
    intro i
    have bad : accepted I f (n i.val) (v i.val) = false := by
      rw [same i.val]
      simp only [accepted,Option.any_some]
      exact decide_eq_false i.property
    simp only [fullAnswer,verifiedLabel,Option.bind_some,id_eq,bad,Bool.false_and,
      Bool.false_eq_true,ite_false]

end
end OwfCommit.CandidateCheck
