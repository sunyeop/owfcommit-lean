import V19CanonicalGateStream
import V19AdaptiveOpcodeWord

/-! The accepted output of the gate machine is the source of the forward
instructions. Zero padding to a common byte width leaves their action intact. -/
namespace OwfCommit.V19AdaptiveGatePayload

open ClassicalInteraction SimulatorCost V19FiniteGateSet V19GateStream
open V19CHVStartupWirePadding (padWord)
open V19AdaptiveInstructionLayer (sector)

def payload (q : ℕ) (input : Message) := input.drop (unary q).length

def bytes (m : ℕ) (xs : Message) : Bits m := fun i => xs[i.val]?.getD false

theorem bytes_eq {m : ℕ} {xs : Message} (fits : xs.length ≤ m) :
    List.ofFn (bytes m xs) = xs ++ List.replicate (m-xs.length) false := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi hj
    by_cases inside : i < xs.length
    · simp [bytes,List.getElem_append_left inside,List.getElem?_eq_getElem inside]
    · rw [List.getElem_append_right (by omega : xs.length ≤ i)]
      simp [bytes,List.getElem?_eq_none (by omega : xs.length ≤ i)]

theorem forward_payload {input : Message} {b : Block} (ok : V19GateStream.decode input = some b) :
    payload b.qubits input = encodeWord (b.forward.map rawStep) ++
      (encodeWord (b.matchPhase.map rawStep) ++ encodeWord (b.zeroPhase.map rawStep)) := by
  rw [V19CanonicalGateStream.encode_of_decode ok]
  simp [payload,encode,encodeRaw,Block.raw,List.append_assoc]

theorem padded_forward {input : Message} {b : Block} (ok : V19GateStream.decode input = some b)
    (s : ℕ) {m : ℕ} (fits : input.length ≤ m) :
    ∃ tail, List.ofFn (bytes m (payload b.qubits input)) =
      encodeWord ((padWord s b.forward).map rawStep) ++ tail := by
  have size : (payload b.qubits input).length ≤ m := by
    simp only [payload,List.length_drop]; omega
  rw [bytes_eq size,forward_payload ok]
  simp only [V19CHVStartupWirePadding.padWord,List.map_map,Function.comp_def,
    V19CHVStartupWirePadding.padStep_raw,List.append_assoc]
  exact ⟨_,rfl⟩

noncomputable section

theorem forward {input : Message} {b : Block} (ok : V19GateStream.decode input = some b)
    (s : ℕ) {m : ℕ} (fits : input.length ≤ m) :
    let stream := bytes m (payload b.qubits input)
    run (V19AdaptiveOpcodeSlots.word (b.qubits+s) m) *
        ProverResponseLaw.insert (sector (b.qubits+s) (V19AdaptiveOpcodeWord.saved stream)) =
      ProverResponseLaw.insert (sector (b.qubits+s) (V19AdaptiveOpcodeWord.saved stream)) *
        run (padWord s b.forward) := by
  obtain ⟨tail,exactBytes⟩ := padded_forward ok s fits
  exact V19AdaptiveOpcodeWord.executes _ _ tail exactBytes

end
end OwfCommit.V19AdaptiveGatePayload
