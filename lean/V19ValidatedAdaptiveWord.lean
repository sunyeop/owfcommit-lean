import V19GatePayloadHeaderExecution
import V19GateStreamPaddingOpening
import V19LiteralBlockValidator

/-! The acceptance condition refers to the actual machine output and its
original declared width. On the rejecting sector no gate acts on the
data, including when an invalid stream starts with a valid instruction. -/
namespace OwfCommit.V19ValidatedAdaptiveWord

open ClassicalInteraction Matrix SimulatorCost V19FiniteGateSet V19GateStream
open V19OpeningControlledGate (Word)
open V19SharedOpeningProgram (Hardware)
open V19GateStreamPaddingOpening (load Loaded)
open V19AdaptiveGatePayload (bytes)
open V19AdaptivePhysicalStream (zeros)
open V19GatePayloadHeaderExecution (stored total)
open private OwfCommit.V19NPLocalResponse.insert_comp from V19NPLocalResponse

set_option backward.isDefEq.respectTransparency false

theorem load_iff_path (H : Hardware) (n d : ℕ) (query : Message) :
    (∃ L, load H n d query = some L) ↔
      ∃ out q, H.gates.run n query = some out ∧ 2^Nat.clog 2 d = d ∧ Nat.clog 2 d ≤ q ∧
        q ≤ H.gates.fuel n ∧ V19LiteralGateLanguage.Path (V19LiteralBlockValidator.edges q) 0 4 out.output := by
  constructor
  · rintro ⟨L,loaded⟩
    obtain ⟨ran,ok⟩ := V19GateStreamPaddingOpening.load_some H n d query loaded
    exact ⟨L.result,L.block.qubits,ran,L.dim,L.fit,V19GateStreamPaddingOpening.loaded_width_le H n d query loaded,
      V19LiteralBlockValidator.path_iff.mpr ⟨L.block,ok,rfl⟩⟩
  · rintro ⟨out,q,ran,dim,fit,_,path⟩
    obtain ⟨b,ok,rfl⟩ := V19LiteralBlockValidator.path_iff.mp path
    let L : Loaded d := ⟨out,b,dim,fit⟩
    exact ⟨L,(V19GateStreamPaddingOpening.load_some_iff H n d query L).mpr ⟨ran,ok⟩⟩

noncomputable section

def word (q m : ℕ) : Word (total q m+2) := V19OpeningNativeControl.word (V19GatePayloadHeaderExecution.word q m)

def bank {m : ℕ} (q : ℕ) (raw : Bits m) (accepted : Bool) :=
  (stored q raw (zeros m)).trans (V19OpeningNativeControl.encoding accepted)

private theorem readout (q m : ℕ) (raw : Bits m) (accepted : Bool) :
    run (word q m) * ProverResponseLaw.insert (bank q raw accepted) =
      ProverResponseLaw.insert (V19OpeningNativeControl.encoding accepted) *
        ((if accepted then run (V19GatePayloadHeaderExecution.word q m) else 1) *
          ProverResponseLaw.insert (stored q raw (zeros m))) := by
  rw [bank,← OwfCommit.V19NPLocalResponse.insert_comp,word,← Matrix.mul_assoc,
    V19OpeningNativeControl.initialized,Matrix.mul_assoc]

theorem rejected {q m : ℕ} (raw : Bits m) :
    run (word q m) * ProverResponseLaw.insert (bank q raw false) = ProverResponseLaw.insert (bank q raw false) := by
  rw [readout]
  simp [bank,OwfCommit.V19NPLocalResponse.insert_comp]

theorem accepted {input : Message} {b : Block} (ok : V19GateStream.decode input = some b)
    (s : ℕ) {m : ℕ} (fits : input.length ≤ m) :
    let E := ProverResponseLaw.insert (bank (b.qubits+s) (bytes m input) true)
    run (word (b.qubits+s) m) * E = E * run (V19CHVStartupWirePadding.padWord s b.forward) := by
  dsimp only
  rw [readout,ite_eq_left rfl,V19GatePayloadHeaderExecution.accepted_forward ok s fits,← Matrix.mul_assoc,
    OwfCommit.V19NPLocalResponse.insert_comp]
  rfl

/-- The physical word and both register capacities depend on the public
clock alone, even when successful calls return different declared widths. -/
theorem native_loaded (H : Hardware) (n d : ℕ) (query : Message) {L : Loaded d} (loaded : load H n d query = some L) :
    let m := H.gates.fuel n
    let E := ProverResponseLaw.insert (bank m (bytes m L.result.output) true)
    ∃ code : Word m, V19GateStreamPadding.interpretAt Block.forward m L.result.output = some code ∧
      run (word m m) * E = E * run code := by
  dsimp only
  obtain ⟨ran,ok⟩ := V19GateStreamPaddingOpening.load_some H n d query loaded
  have bounds := H.gates.run_bounds ran
  have space := V19GateStreamPaddingOpening.loaded_width_le H n d query loaded
  generalize eq : H.gates.fuel n = m at space bounds ⊢
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le space
  exact ⟨_,V19GateStreamPadding.interpretAt_forward_add ok s,accepted ok s (bounds.1.trans bounds.2)⟩

theorem word_length (q m : ℕ) : (word q m).length ≤
    64 * (2*((2*(m+2)+(m+3)^3)*(m*m)) +
      (2*(2+33738*m) + ((2*(2*(5+3*q)+(5+3*q+1)^3)+64)*(2*(3*q+q*q+q*(q*q))))*m)) :=
  (V19OpeningNativeControl.word_length _).trans (Nat.mul_le_mul_left _ (V19GatePayloadHeaderExecution.word_length q m))

end
end OwfCommit.V19ValidatedAdaptiveWord
