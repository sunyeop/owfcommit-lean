import OwfCommit.Arguments.OpeningDevices.Placement
import OwfCommit.Recording.TrialSubspace.Programs
import OwfCommit.Recording.Controller.PairUniform

/-! Uniformity of the two local reads and the full decoder. -/
namespace OwfCommit.OpeningDevice

open ClassicalInteraction RepairOperation TrialSubspace
open TrialSubspace.Bank (Factors up label active slotRepair)
open TrialWireValid (start live size)
open TrialWireNested (Tag both)
open TrialWireLayout (Recorded wires)
open TrialWireCompare (cost)
open TrialWireFinish (CoarseBits AcceptBit block coarseExact)
open TrialWireReport (state)
open TrialWireFinalController (Pair Terminal program)
open RecorderControllerKit (Kit)
open TrialSubspace.Emit (cellCode cellDecode cell_inverse Decoder)
open SourceStopExecution.Recorder (Record)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false


open AdaptiveTrialData (Device Built Tagged)
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin WordAlgorithmMul WordAlgorithmBit
open WordAlgorithmRelease WordAlgorithmGrowth WordAlgorithmLoop
open WordAlgorithmTable (Given)
open WordAlgorithmSum (numEq)
open GateArithmeticTable (index lift room)
open ResponseSamplerData (Access Serves)
open GateArithmeticPacket (cat)
open VerifierInputList (Commands)
open GateStream (rawStep encodeStep)
open MeasuredProgramSpec (record)


variable {X : Type} {r p j g q n k i b : X → ℕ} {u : X → Word}
    {P : ∀ x, Placement (p x) (j x) (g x) (q x) (n x) (k x)}
    {code : ∀ x, Record (i x) (b x) ↪ Bits (q x)}
    {decode : ∀ x, Bits (q x) → Record (i x) (b x)}

private theorem result_eq {n : ℕ} (y : Option (Bits n)) :
    List.ofFn (cellCode n y) = record y := by
  cases y <;> simp [cellCode,RecorderControllerCodec.cell,record,List.ofFn_succ]

theorem witness_decoder (B : Built r u (fun x => (P x).D))
    (U : Computes r u (digits p)) (Q : Computes r u (digits q)) (N : Computes r u (digits n)) :
    Decoder r u (fun x => ((P x).fields.terminal (code x) (decode x)).read)
      (fun _ => record) := by
  intro Y t v a w H W
  let location := fun y => block (p (a y)) (g (a y)) (P (a y)).fields.witness
  have s (y) (l : Fin (n (a y)+1)) :
      (location y l).val =
        p (a y) + ((P (a y)).D.base + (q (a y)+q (a y) + l.val)) := by
    change p (a y) + ((P (a y)).D.read (rightWire _ _ l)).val = _
    rw [(P (a y)).D.span]
    rfl
  let m := fun y => n (a y)+1
  have M := plus H.fit (H.get N) (number H.fit 1)
  have h := room H.fit M
  have I := index H.fit M
  have idx : Given t v m (fun y l => StackProgramUnary.ones (location y l).val) :=
    numEq (plus h (lift H.fit M (H.get U)) (plus h (lift H.fit M (H.get B.offset))
      (plus h (lift H.fit M (plus H.fit (H.get Q) (H.get Q))) I)))
      (g := fun z : Range m => (location z.1 z.2).val) (fun z => (s _ _).symm)
  have R : Computes t v (fun y => List.ofFn (w y ∘ location y)) := by
    apply WordAlgorithmTable.bits (g := fun y => w y ∘ location y) H.fit M
    exact readBit (v := fun z : Range m => w z.1)
      (i := fun z => location z.1 z.2) h
      ((WordAlgorithmPair.tail h).seq (W.restrict (fun z : Range m => z.1))) idx
  exact ((Emit.cell_decoder N) a (fun y => w y ∘ location y) H R).output
    fun y => result_eq _

open RecorderControllerKit (Uniform pad_code)

theorem fields_programs (fit : Fits r u)
    (U : Computes r u (digits p)) (L : Computes r u (digits j))
    (R : Computes r u (digits g)) (K : Computes r u (digits k))
    (Q : Computes r u (digits q))
    (B : Built r u (fun x => (P x).D)) (E : Built r u (fun x => (P x).E))
    (D : Decoder r u decode (fun x z => List.ofFn (code x z))) :
    Programs r u (fun x => ((P x).fields.terminal (code x) (decode x)).plan)
      (fun x z => List.ofFn (code x z)) := by
  have free (x) : (P x).D.base + q x + q x ≤ j x := by
    have a := (P x).D.fits.trans (P x).left
    unfold fieldsWidth at a
    omega
  have A : Uniform r u (fun x => (P x).fields.kit) := by
    refine ⟨U,L,R,K,Q,⟨_,B.offset,fun x => ?_,fun x i => (P x).D.span (leftWire _ _ i)⟩,
      ?_,?_,?_⟩
    · have e := free x
      omega
    · exact numEq E.offset fun x => ((P x).E.span 0).symm
    · change Commands r u (fun x =>
        (TrialWirePad.word (p := p x) rfl (P x).D.word (P x).left).map rawStep)
      simp only [pad_code]
      exact B.commands
    · change Commands r u (fun x =>
        (TrialWirePad.word (p := p x) rfl (P x).E.word (P x).right).map rawStep)
      simp only [pad_code]
      exact E.commands
  have C : Uniform r u (fun x => (P x).fields.withLabel) := by
    refine ⟨U,L,R,K,Q,⟨_,plus fit B.offset Q,free,?_⟩,A.flag,A.first,A.second⟩
    intro x l
    exact ((P x).D.span (middleWire _ _ l)).trans (Nat.add_assoc _ _ _).symm
  have normal := A.programs fit (code := code) D
  have checked := C.programs fit (code := code) D
  exact ⟨normal.trial,checked.read,normal.estimate,normal.test,normal.before,
    normal.observedTest,normal.after,normal.eraseEstimate,normal.eraseTrial⟩

end
end OwfCommit.OpeningDevice
