import OwfCommit.Circuits.Gates.GatePayloadHeader
import OwfCommit.Circuits.AdaptiveControl.AdaptivePhysicalStream

/-! Execute the forward component of accepted gate-generator output on the
data register. The original padded bytes are spectators after copying the
payload, and the entire payload workspace is cleared before returning. -/
namespace OwfCommit.GatePayloadHeaderExecution

open ClassicalInteraction Matrix SimulatorCost FiniteGateSet GateStream
open OpcodeBoundariesPhysical (workspace width registers)
open AdaptivePhysicalStream (bank zeros)
open AdaptiveGatePayload (bytes payload)
open OpeningControlledGate (Word)
open CHVStartupWirePadding (padWord)
open ReversibleTransducerLogic (Layout read)

open private OwfCommit.AdaptiveInstructionLayer.programCoord
  OwfCommit.AdaptiveInstructionLayer.padding_initialized from OwfCommit.Circuits.AdaptiveControl.AdaptiveInstructionLayer
open private OwfCommit.AdaptivePhysicalStream.bank_basis
  OwfCommit.AdaptivePhysicalStream.coord_basis from OwfCommit.Circuits.AdaptiveControl.AdaptivePhysicalStream
open private OwfCommit.NativeResponseSectors.multiply_insert from OwfCommit.Extraction.NativeResponseSectors
open private OwfCommit.NPLocalResponse.insert_comp from OwfCommit.Arguments.Provers.LocalResponse

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

abbrev total (q m : ℕ) := width q m+(m+1)

private def source (q m : ℕ) (i : Fin m) : Fin (total q m) := Fin.natAdd (width q m) (Fin.castAdd 1 i)

private def target (q m : ℕ) (i : Fin m) : Fin (total q m) :=
  Fin.castAdd (m+1) (Fin.castAdd (workspace m) (Fin.natAdd q (Fin.castAdd m i)))

private def spare (q m : ℕ) : Fin (total q m) := Fin.natAdd (width q m) (Fin.natAdd m (0 : Fin 1))

private theorem source_val (q m : ℕ) (i : Fin m) : (source q m i).val = width q m+i.val := rfl
private theorem target_val (q m : ℕ) (i : Fin m) : (target q m i).val = q+i.val := rfl
private theorem spare_val (q m : ℕ) : (spare q m).val = width q m+m := by rfl

def layout (q m : ℕ) : Layout (total q m) m m where
  input := ⟨source q m,by intro i j eq; apply Fin.ext; have h := congrArg Fin.val eq; simp only [source_val] at h; omega⟩
  output := ⟨target q m,by intro i j eq; apply Fin.ext; have h := congrArg Fin.val eq; simp only [target_val] at h; omega⟩
  spare := spare q m
  input_ne_output i j := by
    intro eq
    have h : (source q m i).val = (target q m j).val := congrArg Fin.val eq
    simp only [source_val,target_val,width,OpcodeBoundariesPhysical.payloadWidth] at h
    have := j.isLt
    omega
  input_ne_spare i := by
    intro eq
    have h : (source q m i).val = (spare q m).val := congrArg Fin.val eq
    simp only [source_val,spare_val] at h
    have := i.isLt
    omega
  output_ne_spare i := by
    intro eq
    have h : (target q m i).val = (spare q m).val := congrArg Fin.val eq
    simp only [target_val,spare_val,width,OpcodeBoundariesPhysical.payloadWidth] at h
    have := i.isLt
    omega

def stored {m : ℕ} (q : ℕ) (raw body : Bits m) :=
  (bank q body (zeros m) (workspace m)).trans
    (OwfCommit.AdaptiveInstructionLayer.programCoord (width q m) (Fin.append raw (zeros 1)))

def cells {q m : ℕ} (d : Bits q) (raw body : Bits m) : Bits (total q m) :=
  Fin.append (registers d body (zeros m)) (Fin.append raw (zeros 1))

theorem stored_at {q m : ℕ} (x : Bits q) (raw body : Bits m) :
    stored q raw body (basis q x) = basis _ (cells x raw body) := by
  simp only [stored,Function.Embedding.trans_apply,OwfCommit.AdaptivePhysicalStream.bank_basis,
    OwfCommit.AdaptivePhysicalStream.coord_basis,cells,registers]
  rfl

private theorem reads {q m : ℕ} (d : Bits q) (raw body : Bits m) : read (layout q m) (cells d raw body) = raw := by
  funext j
  simp only [ReversibleTransducerLogic.read,layout,Function.Embedding.coeFn_mk,cells,source,
    Fin.append_right,Fin.append_left]

private theorem written {q m : ℕ} (d : Bits q) (raw body : Bits m) (j : Fin m) :
    cells d raw body ((layout q m).output j) = body j := by
  simp only [layout,Function.Embedding.coeFn_mk,cells,registers,target,Fin.append_right,Fin.append_left]

private theorem unmodified {q m : ℕ} (d : Bits q) (raw a b : Bits m) (i : Fin (total q m))
    (outside : ∀ j, i ≠ (layout q m).output j) : cells d raw a i = cells d raw b i := by
  revert outside
  refine Fin.addCases (fun x => ?_) (fun x => ?_) i
  · refine Fin.addCases (fun x => ?_) (fun x => ?_) x
    · refine Fin.addCases (fun x => ?_) (fun x => ?_) x
      · intro; simp only [cells,registers,Fin.append_left]
      · refine Fin.addCases (fun x => ?_) (fun x => ?_) x
        · intro outside
          exact (outside x rfl).elim
        · intro; simp only [cells,registers,Fin.append_left,Fin.append_right]
    · intro; simp only [cells,registers,Fin.append_left,Fin.append_right]
  · intro; simp only [cells,Fin.append_right]

def header (q m : ℕ) : Word (total q m) := GatePayloadHeader.word (layout q m)

noncomputable def word (q m : ℕ) : Word (total q m) :=
  header q m ++ padWord (m+1) (AdaptivePhysicalStream.word q m) ++ backward (header q m)

noncomputable section
open scoped Classical

private theorem header_action {q m : ℕ} {input : Message} {b : Block}
    (ok : GateStream.decode input = some b) (fits : input.length ≤ m) :
    run (header q m) * ProverResponseLaw.insert (stored q (bytes m input) (zeros m)) =
      ProverResponseLaw.insert (stored q (bytes m input) (bytes m (payload b.qubits input))) := by
  ext i j : 1
  obtain ⟨d,rfl⟩ := (basis q).surjective j
  obtain ⟨a,rfl⟩ := (basis (total q m)).surjective i
  rw [OwfCommit.NativeResponseSectors.multiply_insert,stored_at]
  have copied (j : Fin m) :
      cells d (bytes m input) (bytes m (payload b.qubits input)) ((layout q m).output j) =
        xor (cells d (bytes m input) (zeros m) ((layout q m).output j))
          (bytes m (payload b.qubits input) j) := by
    simp only [written,zeros,Bool.false_xor]
  rw [header,GatePayloadHeader.accepted_entry (layout q m) a _ _ ok fits (reads ..) copied
    (unmodified d (bytes m input) _ _)]
  simp only [ProverResponseLaw.insert,stored_at,(basis (total q m)).injective.eq_iff]

private theorem play {q m : ℕ} (ops : Word q) (raw body : Bits m) (suffix : Message)
    (encoded : List.ofFn body = encodeWord (ops.map rawStep) ++ suffix) :
    run (padWord (m+1) (AdaptivePhysicalStream.word q m)) * ProverResponseLaw.insert (stored q raw body) =
      ProverResponseLaw.insert (stored q raw body) * run ops := by
  have independent := OwfCommit.AdaptiveInstructionLayer.padding_initialized (AdaptivePhysicalStream.word q m)
    (Fin.append raw (zeros 1))
  have inner := AdaptivePhysicalStream.executes ops body suffix encoded
  rw [stored,← OwfCommit.NPLocalResponse.insert_comp,← Matrix.mul_assoc,independent,
    Matrix.mul_assoc,inner,← Matrix.mul_assoc]

/-- Apply the accepted forward list, preserving the original bytes and
restoring every additional wire, for every retained data column. -/
theorem accepted_forward {input : Message} {b : Block} (ok : GateStream.decode input = some b)
    (s : ℕ) {m : ℕ} (fits : input.length ≤ m) :
    run (word (b.qubits+s) m) * ProverResponseLaw.insert (stored (b.qubits+s) (bytes m input) (zeros m)) =
      ProverResponseLaw.insert (stored (b.qubits+s) (bytes m input) (zeros m)) * run (padWord s b.forward) := by
  obtain ⟨tail,encoded⟩ := AdaptiveGatePayload.padded_forward ok s fits
  have head := header_action (q := b.qubits+s) ok fits
  have applyWord := play (padWord s b.forward) (bytes m input) (bytes m (payload b.qubits input)) tail encoded
  have restore : run (backward (header (b.qubits+s) m)) *
      ProverResponseLaw.insert (stored (b.qubits+s) (bytes m input) (bytes m (payload b.qubits input))) =
      ProverResponseLaw.insert (stored (b.qubits+s) (bytes m input) (zeros m)) := by
    rw [← head,run_backward,← Matrix.mul_assoc]
    have gram : (run (header (b.qubits+s) m))ᴴ * run (header (b.qubits+s) m) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_unitaryGroup_iff.mpr (run_unitary _))
    rw [gram,Matrix.one_mul]
  rw [word,run_append,run_append,Matrix.mul_assoc,Matrix.mul_assoc,head,applyWord,← Matrix.mul_assoc,restore]

end

theorem word_length (q m : ℕ) : (word q m).length ≤
    2*((2*(m+2)+(m+3)^3)*(m*m)) +
      (2*(2+33738*m) + ((2*(2*(5+3*q)+(5+3*q+1)^3)+64)*(2*(3*q+q*q+q*(q*q))))*m) := by
  have h := GatePayloadHeader.word_length (layout q m)
  have body := AdaptivePhysicalStream.word_length q m
  simp only [word,List.length_append,CHVStartupWirePadding.padWord_length,backward,List.length_map,List.length_reverse,header]
  omega

end OwfCommit.GatePayloadHeaderExecution
