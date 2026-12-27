import OwfCommit.Circuits.AdaptiveControl.AdaptiveGatePayload
import OwfCommit.Circuits.Gates.OpcodeBoundariesPhysical

/-! A fixed addressed circuit executes the serialized instructions while
leaving the byte register intact and returning every auxiliary wire to zero. -/
namespace OwfCommit.AdaptivePhysicalStream

open ClassicalInteraction Matrix SimulatorCost FiniteGateSet GateStream
open OpcodeBoundariesPhysical (workspace width markerBits registers)
open AdaptiveInstructionLayer (sector)
open OpeningControlledGate (Word)
open private OwfCommit.AdaptiveInstructionLayer.programCoord
  OwfCommit.AdaptiveInstructionLayer.coord_at OwfCommit.AdaptiveInstructionLayer.padding_initialized
  from OwfCommit.Circuits.AdaptiveControl.AdaptiveInstructionLayer
open private OwfCommit.NPLocalResponse.insert_comp from OwfCommit.Arguments.Provers.LocalResponse
open private OwfCommit.NativeResponseSectors.multiply_insert from OwfCommit.Extraction.NativeResponseSectors

set_option backward.isDefEq.respectTransparency false

private abbrev coord := @OwfCommit.AdaptiveInstructionLayer.programCoord
def zeros (n : ℕ) : Bits n := fun _ => false

def bank {m : ℕ} (q : ℕ) (b f : Bits m) (k : ℕ) :=
  (coord q (Fin.append b f)).trans (coord (q+(m+m)) (zeros k))

private theorem coord_basis {p n : ℕ} (bits : Bits n) (x : Bits p) :
    coord p bits (basis p x) = basis _ (Fin.append x bits) := by
  change CHVStartupWirePadding.pairBasis p n (basis p x,basis n bits) = _
  simp

private theorem bank_basis {q m : ℕ} (d : Bits q) (b f : Bits m) (k : ℕ) :
    bank q b f k (basis q d) = basis _ (Fin.append (Fin.append d (Fin.append b f)) (zeros k)) := by
  simp [bank,coord_basis]

private def moveWord {u v : ℕ} (h : u=v) (word : Word u) : Word v := h ▸ word
private def moveBank {q u v : ℕ} (h : u=v) (e : Fin (2^q) ↪ Fin (2^u)) : Fin (2^q) ↪ Fin (2^v) := h ▸ e

private theorem move_action {q u v : ℕ} (h : u=v) (w : Word u) (e : Fin (2^q) ↪ Fin (2^u))
    (a : Operator (2^q)) (ok : run w * ProverResponseLaw.insert e = ProverResponseLaw.insert e * a) :
    run (moveWord h w) * ProverResponseLaw.insert (moveBank h e) =
      ProverResponseLaw.insert (moveBank h e) * a := by subst v; exact ok

private theorem move_at {q u v : ℕ} (h : u=v) (e : Fin (2^q) ↪ Fin (2^u)) (x : Fin (2^q)) :
    (moveBank h e x).val = (e x).val := by subst v; rfl

private theorem basis_at_cast {a b : ℕ} (h : a=b) (x : Bits b) :
    (basis a (x ∘ Fin.cast h)).val = (basis b x).val := by subst b; rfl

private theorem bits_zero {n : ℕ} (x : Bits n) :
    OpeningNativeControl.bits false x = Fin.append x (zeros 2) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [OpeningNativeControl.bits,Fin.append_left]
  · simp [OpeningNativeControl.bits,Fin.append_right,zeros]

private theorem zero_append (a b : ℕ) : Fin.append (zeros a) (zeros b) = zeros (a+b) :=
  funext (Fin.addCases (fun _ => Fin.append_left ..) (fun _ => Fin.append_right ..))

private theorem split_bank {q m k : ℕ} (b f : Bits m) (h : 2 ≤ k) :
    let r := k-2
    let eq : q+(m+m)+2+r = q+(m+m)+k := by omega
    moveBank eq ((sector q (Fin.append b f)).trans (coord _ (zeros r))) = bank q b f k := by
  dsimp only
  ext j
  obtain ⟨x,rfl⟩ := (basis q).surjective j
  rw [move_at,bank_basis]
  change (coord _ (zeros (k-2)) (sector q (Fin.append b f) (basis q x))).val = _
  rw [sector,OwfCommit.AdaptiveInstructionLayer.coord_at,coord_basis,bits_zero,Fin.append_assoc,
    zero_append,basis_at_cast]
  rw [show 2+(k-2) = k by omega]

private def middle (q m : ℕ) : Word (width q m) :=
  moveWord (by have := OpcodeBoundariesPhysical.workspace_ge_two m; unfold width OpcodeBoundariesPhysical.payloadWidth; omega)
    (CHVStartupWirePadding.padWord (workspace m-2) (AdaptiveOpcodeSlots.word q m))

noncomputable section

local notation "J[" q "," b "," f "]" => ProverResponseLaw.insert (bank q b f (workspace _))

private theorem marked {q m : ℕ} (b f : Bits m) :
    run (OpcodeBoundariesPhysical.word q m) * J[q,b,f] =
      J[q,b,(fun i => xor (f i) (markerBits b i))] := by
  ext j k : 1
  obtain ⟨x,rfl⟩ := (basis q).surjective k
  obtain ⟨y,rfl⟩ := (basis (width q m)).surjective j
  rw [OwfCommit.NativeResponseSectors.multiply_insert,bank_basis]
  change run _ (basis _ y) (basis _ (registers x b f)) = _
  rw [OpcodeBoundariesPhysical.entry]
  simp [ProverResponseLaw.insert,bank_basis,registers]
  rfl

private theorem middle_action {q m : ℕ} (ops : Word q) (b : Bits m) (suffix : Message)
    (ok : List.ofFn b = encodeWord (ops.map rawStep) ++ suffix) :
    run (middle q m) * J[q,b,markerBits b] = J[q,b,markerBits b] * run ops := by
  let e := sector q (Fin.append b (markerBits b))
  let r := workspace m-2
  let i := coord (q+(m+m)+2) (zeros r)
  have eok : run (AdaptiveOpcodeSlots.word q m) * ProverResponseLaw.insert e =
      ProverResponseLaw.insert e * run ops := AdaptiveOpcodeWord.executes ops b suffix ok
  have h := OwfCommit.AdaptiveInstructionLayer.padding_initialized (AdaptiveOpcodeSlots.word q m) (zeros r)
  have action : run (CHVStartupWirePadding.padWord r (AdaptiveOpcodeSlots.word q m)) *
      ProverResponseLaw.insert (e.trans i) = ProverResponseLaw.insert (e.trans i) * run ops := by
    rw [← OwfCommit.NPLocalResponse.insert_comp,← Matrix.mul_assoc,h,Matrix.mul_assoc,eok,← Matrix.mul_assoc]
  have fit := OpcodeBoundariesPhysical.workspace_ge_two m
  have eq : q+(m+m)+2+r = width q m := by dsimp [r,width,OpcodeBoundariesPhysical.payloadWidth]; omega
  have moved := move_action eq _ _ _ action
  rw [show moveBank eq (e.trans i) = bank q b (markerBits b) (workspace m) from split_bank b _ fit] at moved
  exact moved

def word (q m : ℕ) : Word (width q m) :=
  OpcodeBoundariesPhysical.word q m ++ middle q m ++ OpcodeBoundariesPhysical.word q m

theorem executes {q m : ℕ} (ops : Word q) (b : Bits m) (suffix : Message)
    (ok : List.ofFn b = encodeWord (ops.map rawStep) ++ suffix) :
    run (word q m) * J[q,b,zeros m] = J[q,b,zeros m] * run ops := by
  rw [word,run_append,run_append,Matrix.mul_assoc,Matrix.mul_assoc,marked]
  simp only [zeros,Bool.false_xor]
  rw [middle_action ops b suffix ok,← Matrix.mul_assoc,marked]
  simp
  rfl

/-- The same circuit suffices for all accepted blocks that fit the two
public register widths. Each pass over the saved bytes has polynomial cost. -/
theorem word_length (q m : ℕ) : (word q m).length ≤
    2*(2+33738*m) + ((2*(2*(5+3*q)+(5+3*q+1)^3)+64)*(2*(3*q+q*q+q*(q*q))))*m := by
  have stable {u v : ℕ} (h : u=v) (w : Word u) : (moveWord h w).length = w.length := by
    subst v
    rfl
  simp only [word,List.length_append,middle,stable,CHVStartupWirePadding.padWord_length]
  have scan := OpcodeBoundariesPhysical.word_length q m
  have main := AdaptiveOpcodeSlots.word_length q m
  omega

theorem accepted_forward {input : Message} {b : Block} (ok : GateStream.decode input = some b)
    (s : ℕ) {m : ℕ} (fits : input.length ≤ m) :
    let tape := AdaptiveGatePayload.bytes m (AdaptiveGatePayload.payload b.qubits input)
    run (word (b.qubits+s) m) * J[b.qubits+s,tape,zeros m] =
      J[b.qubits+s,tape,zeros m] * run (CHVStartupWirePadding.padWord s b.forward) := by
  obtain ⟨tail,actual⟩ := AdaptiveGatePayload.padded_forward ok s fits
  exact executes _ _ tail actual

end
end OwfCommit.AdaptivePhysicalStream
