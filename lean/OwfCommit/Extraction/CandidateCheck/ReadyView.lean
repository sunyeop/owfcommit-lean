import OwfCommit.Arguments.OpeningDevices.Placement
import OwfCommit.Extraction.CandidateCheck.Compute
import OwfCommit.Recording.ResponseSampler.View

/-! Emit the raw and checked source labels and the terminal verdict
on a common register, including both failures of the trial decoder. -/
namespace OwfCommit.CandidateCheckReadyView

open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin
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
open ProtectedMiss (sitesAt)
open ResponseSamplerCell (entry)
open ResponseSamplerView (View Empty empty_read)
open OpeningDevice (jointCode fieldsWidth)
open CandidateCheck (checkedRead fullAnswer checkedRead_code fullAnswer_code verifiedLabel coarse)
open HeavyValidOpenings (accepted)
open WordAlgorithmBit (uniformBits)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3100
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ProtocolGrid.schedule

private theorem append {m n : ℕ} (x : Bits m) (y : Bits n) :
    List.ofFn (Fin.append x y) = List.ofFn x ++ List.ofFn y := by
  rw [List.ofFn_add]
  simp

theorem pack {X : Type} {r n q : X → ℕ} {u : X → Word}
    {x y : ∀ i, Bits (q i)} {z : ∀ i, Bits (n i+1)} (input : Fits r u)
    (A : Computes r u (fun i => List.ofFn (x i)))
    (B : Computes r u (fun i => List.ofFn (y i)))
    (C : Computes r u (fun i => List.ofFn (z i))) :
    Computes r u (fun i => List.ofFn (OpeningDevice.pack (x i) (y i) (z i))) := by
  apply (cat input (cat input A B) C).output
  intro i
  rw [OpeningDevice.pack,append,append]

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
    {target : ∀ x, Bits (ThresholdParameters.output (n x) 0 + TreeSourceExtraction.pivots (n x) (d (n x)))}
    {t : X → Transcript}
    (exactLen : ∀ x, (t x).length = sitesAt I f (n x))
    (same : ∀ x, v x = some (entry (n x) (sitesAt I f (n x)) (t x) (exactLen x)))
    (hf : Secure f) (K : IndexedWireHash.Code I) (W : WidthCode d)
    (input : Fits r u) (N : Num r u n) (C : Num r u (fun x => (c x).val))
    (P : Num r u (fun x => (p x).site.val)) (T : History r u t)
    (R : History r u (fun x => encodeFrom 0 (τ x)))

    (B : Num r u b) (Z : Num r u (fun x => (s x).val))
    (Gbits : Computes r u (fun x => List.ofFn ((basis _).symm (g x))))
    (Target : Computes r u (fun x => List.ofFn (target x)))

include input N B in
theorem empty_code (bad : ∀ x, Empty I f (n x) (v x)) :
    Computes r u (fun x => List.ofFn (jointCode (code (n x) (b x))
      (ResponseSamplerLabel.read I f (n x) (b x) (s x) (g x))
      (checkedRead (G x) (b x) (c x) (j x) (p x) (τ x) (s x) (g x))
      (fullAnswer (G x) (b x) (c x) (j x) (p x) (τ x) (target x)) (v x))) := by
  have no := ResponseSamplerFingerprint.no input N B
  have off : Computes r u (fun x => List.ofFn (RecorderControllerCodec.cell (none : Option (Bits (n x))))) :=
    (uniformBits input (plus input N (number input 1)) false).output
      (fun _ => (List.ofFn_const _ false).symm)
  apply (pack input no no off).output
  intro x
  have miss : accepted I f (n x) (v x) = false := by
    rcases bad x with eq | eq
    · rw [eq]
      rfl
    · rw [eq]
      apply decide_eq_false
      intro ok
      exact Bool.false_ne_true (ok (p x).site)
  have r := empty_read (bad x) (s x) (g x)
  have ce : checkedRead (G x) (b x) (c x) (j x) (p x) (τ x) (s x) (g x) (some (v x)) = none := by
    rw [coarse,r]
    split <;> rfl
  have fe : fullAnswer (G x) (b x) (c x) (j x) (p x) (τ x) (target x) (some (v x)) = none := by
    simp only [fullAnswer,verifiedLabel,Option.bind_some,id_eq,miss,Bool.false_and,
      Bool.false_eq_true,ite_false]
  simp only [jointCode,r,ce,fe]
  rfl

include input N B in
theorem none_code :
    Computes r u (fun x => List.ofFn (jointCode (code (n x) (b x))
      (ResponseSamplerLabel.read I f (n x) (b x) (s x) (g x))
      (checkedRead (G x) (b x) (c x) (j x) (p x) (τ x) (s x) (g x))
      (fullAnswer (G x) (b x) (c x) (j x) (p x) (τ x) (target x)) none)) :=
  empty_code (b := b) G c j p τ (s := s) (g := g) (target := target)
    (v := fun _ => none) input N B (fun _ => Or.inl rfl)

include same hf K W input N C P T R B Z Gbits Target in
theorem parsed :
    Computes r u (fun x => List.ofFn (jointCode (code (n x) (b x))
      (ResponseSamplerLabel.read I f (n x) (b x) (s x) (g x))
      (checkedRead (G x) (b x) (c x) (j x) (p x) (τ x) (s x) (g x))
      (fullAnswer (G x) (b x) (c x) (j x) (p x) (τ x) (target x)) (v x))) := by
  have raw := ResponseSamplerSelected.selected (I := I) (v := v) (t := t)
    (z := s) (g := g) exactLen same hf W input N B T Z Gbits
  have checked := checkedRead_code (b := b) G c j p τ (v := v) (s := s) (g := g)
    (t := t) exactLen same hf K W input N C P T R B Z Gbits
  have out := fullAnswer_code (b := b) G c j p τ (v := v)
    (t := t) exactLen same hf K W input N C P T R target Target
  exact pack input raw checked out

include hf K W input N C P R B Z Gbits Target in
theorem uniform (V : View I f r u n v) :
    Computes r u (fun x => List.ofFn (jointCode (code (n x) (b x))
      (ResponseSamplerLabel.read I f (n x) (b x) (s x) (g x))
      (checkedRead (G x) (b x) (c x) (j x) (p x) (τ x) (s x) (g x))
      (fullAnswer (G x) (b x) (c x) (j x) (p x) (τ x) (target x)) (v x))) := by
  apply V
  · intro Y m t len eq hist
    exact parsed (b := fun y => b (m y)) (fun y => G (m y)) (fun y => c (m y))
      (fun y => j (m y)) (fun y => p (m y)) (fun y => τ (m y))
      (v := fun y => v (m y)) (t := t) (s := fun y => s (m y)) (g := fun y => g (m y))
      (target := fun y => target (m y)) len eq hf K W (input.restrict m) (N.restrict m)
      (C.restrict m) (P.restrict m) hist (R.restrict m) (B.restrict m) (Z.restrict m)
      (Gbits.restrict m) (Target.restrict m)
  · intro Y m eq
    exact empty_code (b := fun y => b (m y)) (fun y => G (m y)) (fun y => c (m y))
      (fun y => j (m y)) (fun y => p (m y)) (fun y => τ (m y))
      (v := fun y => v (m y)) (s := fun y => s (m y)) (g := fun y => g (m y))
      (target := fun y => target (m y)) (input.restrict m) (N.restrict m)
      (B.restrict m) (fun y => Or.inr (eq y))
  · intro Y m eq
    exact empty_code (b := fun y => b (m y)) (fun y => G (m y)) (fun y => c (m y))
      (fun y => j (m y)) (fun y => p (m y)) (fun y => τ (m y))
      (v := fun y => v (m y)) (s := fun y => s (m y)) (g := fun y => g (m y))
      (target := fun y => target (m y)) (input.restrict m) (N.restrict m)
      (B.restrict m) (fun y => Or.inl (eq y))

end
end OwfCommit.CandidateCheckReadyView
