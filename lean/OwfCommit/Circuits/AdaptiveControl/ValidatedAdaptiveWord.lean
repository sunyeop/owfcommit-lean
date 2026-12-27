import OwfCommit.Circuits.Gates.GatePayloadHeaderExecution
import OwfCommit.Circuits.Gates.GateStreamPaddingOpening
import OwfCommit.Circuits.Gates.LiteralBlockValidator

/-! The acceptance condition refers to the actual machine output and its
original declared width. On the rejecting sector no gate acts on the
data, including when an invalid stream starts with a valid instruction. -/
namespace OwfCommit.ValidatedAdaptiveWord

open ClassicalInteraction Matrix SimulatorCost FiniteGateSet GateStream
open OpeningControlledGate (Word)
open SharedOpeningProgram (Hardware)
open GateStreamPaddingOpening (load Loaded)
open AdaptiveGatePayload (bytes)
open AdaptivePhysicalStream (zeros)
open GatePayloadHeaderExecution (stored total)
open private OwfCommit.NPLocalResponse.insert_comp from OwfCommit.Arguments.Provers.LocalResponse

set_option backward.isDefEq.respectTransparency false

theorem load_iff_path (H : Hardware) (n d : ℕ) (query : Message) :
    (∃ L, load H n d query = some L) ↔
      ∃ out q, H.gates.run n query = some out ∧ 2^Nat.clog 2 d = d ∧ Nat.clog 2 d ≤ q ∧
        q ≤ H.gates.fuel n ∧ LiteralGateLanguage.Path (LiteralBlockValidator.edges q) 0 4 out.output := by
  constructor
  · rintro ⟨L,loaded⟩
    obtain ⟨ran,ok⟩ := GateStreamPaddingOpening.load_some H n d query loaded
    exact ⟨L.result,L.block.qubits,ran,L.dim,L.fit,GateStreamPaddingOpening.loaded_width_le H n d query loaded,
      LiteralBlockValidator.path_iff.mpr ⟨L.block,ok,rfl⟩⟩
  · rintro ⟨out,q,ran,dim,fit,_,path⟩
    obtain ⟨b,ok,rfl⟩ := LiteralBlockValidator.path_iff.mp path
    let L : Loaded d := ⟨out,b,dim,fit⟩
    exact ⟨L,(GateStreamPaddingOpening.load_some_iff H n d query L).mpr ⟨ran,ok⟩⟩

noncomputable section

def word (q m : ℕ) : Word (total q m+2) := OpeningNativeControl.word (GatePayloadHeaderExecution.word q m)

def bank {m : ℕ} (q : ℕ) (raw : Bits m) (accepted : Bool) :=
  (stored q raw (zeros m)).trans (OpeningNativeControl.encoding accepted)

private theorem readout (q m : ℕ) (raw : Bits m) (accepted : Bool) :
    run (word q m) * ProverResponseLaw.insert (bank q raw accepted) =
      ProverResponseLaw.insert (OpeningNativeControl.encoding accepted) *
        ((if accepted then run (GatePayloadHeaderExecution.word q m) else 1) *
          ProverResponseLaw.insert (stored q raw (zeros m))) := by
  rw [bank,← OwfCommit.NPLocalResponse.insert_comp,word,← Matrix.mul_assoc,
    OpeningNativeControl.initialized,Matrix.mul_assoc]

theorem rejected {q m : ℕ} (raw : Bits m) :
    run (word q m) * ProverResponseLaw.insert (bank q raw false) = ProverResponseLaw.insert (bank q raw false) := by
  rw [readout]
  simp [bank,OwfCommit.NPLocalResponse.insert_comp]

theorem accepted {input : Message} {b : Block} (ok : GateStream.decode input = some b)
    (s : ℕ) {m : ℕ} (fits : input.length ≤ m) :
    let E := ProverResponseLaw.insert (bank (b.qubits+s) (bytes m input) true)
    run (word (b.qubits+s) m) * E = E * run (CHVStartupWirePadding.padWord s b.forward) := by
  dsimp only
  rw [readout,ite_eq_left rfl,GatePayloadHeaderExecution.accepted_forward ok s fits,← Matrix.mul_assoc,
    OwfCommit.NPLocalResponse.insert_comp]
  rfl

/-- The physical word and both register capacities depend on the public
clock alone, even when successful calls return different declared widths. -/
theorem native_loaded (H : Hardware) (n d : ℕ) (query : Message) {L : Loaded d} (loaded : load H n d query = some L) :
    let m := H.gates.fuel n
    let E := ProverResponseLaw.insert (bank m (bytes m L.result.output) true)
    ∃ code : Word m, GateStreamPadding.interpretAt Block.forward m L.result.output = some code ∧
      run (word m m) * E = E * run code := by
  dsimp only
  obtain ⟨ran,ok⟩ := GateStreamPaddingOpening.load_some H n d query loaded
  have bounds := H.gates.run_bounds ran
  have space := GateStreamPaddingOpening.loaded_width_le H n d query loaded
  generalize eq : H.gates.fuel n = m at space bounds ⊢
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le space
  exact ⟨_,GateStreamPadding.interpretAt_forward_add ok s,accepted ok s (bounds.1.trans bounds.2)⟩

theorem word_length (q m : ℕ) : (word q m).length ≤
    64 * (2*((2*(m+2)+(m+3)^3)*(m*m)) +
      (2*(2+33738*m) + ((2*(2*(5+3*q)+(5+3*q+1)^3)+64)*(2*(3*q+q*q+q*(q*q))))*m)) :=
  (OpeningNativeControl.word_length _).trans (Nat.mul_le_mul_left _ (GatePayloadHeaderExecution.word_length q m))

end
end OwfCommit.ValidatedAdaptiveWord
