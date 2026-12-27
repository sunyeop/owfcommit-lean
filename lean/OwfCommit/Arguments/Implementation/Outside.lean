import OwfCommit.Arguments.Implementation.Physical

/-! Preservation of the other physical operations, including both possible binary readout probabilities and all basis labels. -/
namespace OwfCommit.ArgumentImplementationOutside

open ClassicalInteraction NativeSenderOpening
open StackProgramCode (Word)
open NPRowCodec (encodeNat encodeTranscript)
open SharedOpeningProgram (Hardware adaptive adaptivePhysical guarded sourcePhysical SourceWord)
open SharedOpening (report observe decodeReport)
open SenderMachine (memory width initialized initializeSource)
open ArgumentImplementationFields ArgumentImplementationQuery
open OpeningLiveSend (graphQuery encode)
open WordAlgorithmTotal (output)
open ArgumentImplementationObserve (request native op answer)
open ArgumentImplementationDispatch (Outside)
open ArgumentImplementationInstall (Installed Call Readback)
open GateOpening (Read Send inputBlank)
open FiniteGateSet (gates)
open SenderMachine (Query)
open SharedOpeningProgram (guarded_false)
open ProverInstruments (State Action)
noncomputable section
open ArgumentImplementationPhysical (circuit action readout select label)
open ArgumentImplementationInstall (Tables)
open ArgumentImplementationDispatch (Tag)
open scoped Classical
set_option quotPrecheck false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2200

open private OwfCommit.SenderMachine.Query.payload from OwfCommit.Model.SenderMachine

theorem source (n : ℕ) : Outside n (Query.source n).encode :=
  ⟨.source,[],by simp [Query.encode,SharedOpeningProgram.Query.encode,Tag.bits]⟩

theorem first (n : ℕ) (t : Transcript) (c : Word) : Outside n (query n 0 t c) :=
  ⟨.first,encodeTranscript t ++ GraphWire.frame c,by
    have z : encodeNat 0 = [false] := rfl
    simp [query,Query.encode,OwfCommit.SenderMachine.Query.payload,Tag.bits,z,List.append_assoc]⟩

theorem prepare (n : ℕ) (t : Transcript) (c : Word) : Outside n (Query.prepare n t c).encode :=
  ⟨.prepare,encodeTranscript t ++ GraphWire.frame c,by
    simp [Query.encode,OwfCommit.SenderMachine.Query.payload,Tag.bits,List.append_assoc]⟩

theorem read (n : ℕ) (t : Transcript) (c : Word) : Outside n (Query.read n t c).encode :=
  ⟨.read,encodeTranscript t ++ GraphWire.frame c,by
    simp [Query.encode,OwfCommit.SenderMachine.Query.payload,Tag.bits,List.append_assoc]⟩

theorem labels (n : ℕ) (t : Transcript) (c : Word) : Outside n (Query.label n t c).encode :=
  ⟨.label,encodeTranscript t ++ GraphWire.frame c,by
    simp [Query.encode,OwfCommit.SenderMachine.Query.payload,Tag.bits,List.append_assoc]⟩

theorem sizes (n j : ℕ) (t : Transcript) (c : Word) :
    (Query.source n).encode.length ≤ (query n j t c).length ∧
    (Query.prepare n t c).encode.length ≤ (query n j t c).length ∧
    (Query.read n t c).encode.length ≤ (query n j t c).length ∧
    (Query.label n t c).encode.length ≤ (query n j t c).length := by
  simp only [query,Query.encode,SharedOpeningProgram.Query.encode,OwfCommit.SenderMachine.Query.payload,
    List.length_cons,List.length_append]
  omega

variable {H B U : Hardware} {L : ℕ → ℕ} {write : Call H L → Word}
  (I : Tables H L B U write) {n j : ℕ} {t : Transcript} {c : Word}

include I in
theorem same_source (fit : (query n j t c).length ≤ L n) :
    sourcePhysical U n = sourcePhysical B n :=
  ArgumentImplementationPhysical.source_congr (I.gate n _ (source n) ((sizes ..).1.trans fit))

include I in
theorem same_first (fit : (query n 0 t c).length ≤ L n) (S : SourceWord) :
    (circuit U n S).send 0 t c = (circuit B n S).send 0 t c :=
  ArgumentImplementationPhysical.action_eq (d := 2^S.memoryBits) (q := .send n 0 t c) I (first ..) fit

include I in
theorem same_label (fit : (query n j t c).length ≤ L n) {p : ℕ}
    (room : p ≤ B.gates.fuel n) (i : Fin (2^p)) :
    label U n t c i.val = label B n t c i.val := by
  have tag := (sizes n j t c).2.2.2.trans fit
  apply I.other n _ ((labels n t c).extra (encodeNat i.val))
  rw [List.length_append,ArgumentImplementationInstall.cap]
  have := ArgumentImplementationInstall.label_length i
  omega

def testOf {d : ℕ} (t : Transcript) (ρ : State d) (A : OutputChannel.Channel d d)
    (R : Instrument Bool d) (W : Fin d → Word) : OpeningTest where
  dim := d
  transcript _ := t
  bit i := (W i).headD false
  witness i := (W i).drop 1
  state := A.apply ρ.density
  effect := readEffect R true
  state_pos := A.apply_pos ρ.positive
  trace_le_one := by rw [OutputChannel.Channel.trace_apply,ρ.normalized]; simp
  effect_pos := readEffect_pos _ true
  effect_le_one := readEffect_le_one _
  classical_state _ _ different := (different rfl).elim
  classical_effect _ _ different := (different rfl).elim

def terminal (B : Hardware) (n d : ℕ) (t : Transcript) (c : Word) (ρ : State d) :=
  testOf t ρ (initialized (select B n d (.prepare n t c)).1).prepare.actual
    (readout B n (select B n d (.read n t c))) (fun i => label B n t c i.val)

include I in
theorem same_terminal (fit : (query n j t c).length ≤ L n) {p : ℕ}
    (room : p ≤ B.gates.fuel n) (ρ : State (2^p)) :
    terminal U n (2^p) t c ρ = terminal B n (2^p) t c ρ := by
  have prep := ArgumentImplementationPhysical.select_eq (q := .prepare n t c)
    (I.gate n _ (prepare n t c) ((sizes n j t c).2.1.trans fit)) (2^p)
  have rd := ArgumentImplementationPhysical.readout_eq (d := 2^p) (q := .read n t c) I
    (read n t c) ((sizes n j t c).2.2.1.trans fit)
  have lbl : (fun i : Fin (2^p) => label U n t c i.val) =
      (fun i => label B n t c i.val) := funext (same_label I fit room)
  rw [terminal,terminal,prep,rd,lbl]

end
end OwfCommit.ArgumentImplementationOutside
