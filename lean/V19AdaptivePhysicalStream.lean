import V19AdaptiveGatePayload
import V19OpcodeBoundariesPhysical

/-! A fixed addressed circuit executes the serialized instructions while
leaving the byte register intact and returning every auxiliary wire to zero. -/
namespace OwfCommit.V19AdaptivePhysicalStream

open ClassicalInteraction Matrix SimulatorCost V19FiniteGateSet V19GateStream
open V19OpcodeBoundariesPhysical (workspace width markerBits registers)
open V19AdaptiveInstructionLayer (sector)
open V19OpeningControlledGate (Word)
open private OwfCommit.V19AdaptiveInstructionLayer.programCoord
  OwfCommit.V19AdaptiveInstructionLayer.coord_at OwfCommit.V19AdaptiveInstructionLayer.padding_initialized
  from V19AdaptiveInstructionLayer
open private OwfCommit.V19NPLocalResponse.insert_comp from V19NPLocalResponse
open private OwfCommit.NativeResponseSectors.multiply_insert from NativeResponseSectors

set_option backward.isDefEq.respectTransparency false

private abbrev coord := @OwfCommit.V19AdaptiveInstructionLayer.programCoord
def zeros (n : ℕ) : Bits n := fun _ => false

def bank {m : ℕ} (q : ℕ) (b f : Bits m) (k : ℕ) :=
  (coord q (Fin.append b f)).trans (coord (q+(m+m)) (zeros k))

private theorem coord_basis {p n : ℕ} (bits : Bits n) (x : Bits p) :
    coord p bits (basis p x) = basis _ (Fin.append x bits) := by
  change V19CHVStartupWirePadding.pairBasis p n (basis p x,basis n bits) = _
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
    V19OpeningNativeControl.bits false x = Fin.append x (zeros 2) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [V19OpeningNativeControl.bits,Fin.append_left]
  · simp [V19OpeningNativeControl.bits,Fin.append_right,zeros]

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
  rw [sector,OwfCommit.V19AdaptiveInstructionLayer.coord_at,coord_basis,bits_zero,Fin.append_assoc,
    zero_append,basis_at_cast]
  rw [show 2+(k-2) = k by omega]

private def middle (q m : ℕ) : Word (width q m) :=
  moveWord (by have := V19OpcodeBoundariesPhysical.workspace_ge_two m; unfold width V19OpcodeBoundariesPhysical.payloadWidth; omega)
    (V19CHVStartupWirePadding.padWord (workspace m-2) (V19AdaptiveOpcodeSlots.word q m))

noncomputable section

local notation "J[" q "," b "," f "]" => ProverResponseLaw.insert (bank q b f (workspace _))

private theorem marked {q m : ℕ} (b f : Bits m) :
    run (V19OpcodeBoundariesPhysical.word q m) * J[q,b,f] =
      J[q,b,(fun i => xor (f i) (markerBits b i))] := by
  ext j k : 1
  obtain ⟨x,rfl⟩ := (basis q).surjective k
  obtain ⟨y,rfl⟩ := (basis (width q m)).surjective j
  rw [OwfCommit.NativeResponseSectors.multiply_insert,bank_basis]
  change run _ (basis _ y) (basis _ (registers x b f)) = _
  rw [V19OpcodeBoundariesPhysical.entry]
  simp [ProverResponseLaw.insert,bank_basis,registers]
  rfl

private theorem middle_action {q m : ℕ} (ops : Word q) (b : Bits m) (suffix : Message)
    (ok : List.ofFn b = encodeWord (ops.map rawStep) ++ suffix) :
    run (middle q m) * J[q,b,markerBits b] = J[q,b,markerBits b] * run ops := by
  let e := sector q (Fin.append b (markerBits b))
  let r := workspace m-2
  let i := coord (q+(m+m)+2) (zeros r)
  have eok : run (V19AdaptiveOpcodeSlots.word q m) * ProverResponseLaw.insert e =
      ProverResponseLaw.insert e * run ops := V19AdaptiveOpcodeWord.executes ops b suffix ok
  have h := OwfCommit.V19AdaptiveInstructionLayer.padding_initialized (V19AdaptiveOpcodeSlots.word q m) (zeros r)
  have action : run (V19CHVStartupWirePadding.padWord r (V19AdaptiveOpcodeSlots.word q m)) *
      ProverResponseLaw.insert (e.trans i) = ProverResponseLaw.insert (e.trans i) * run ops := by
    rw [← OwfCommit.V19NPLocalResponse.insert_comp,← Matrix.mul_assoc,h,Matrix.mul_assoc,eok,← Matrix.mul_assoc]
  have fit := V19OpcodeBoundariesPhysical.workspace_ge_two m
  have eq : q+(m+m)+2+r = width q m := by dsimp [r,width,V19OpcodeBoundariesPhysical.payloadWidth]; omega
  have moved := move_action eq _ _ _ action
  rw [show moveBank eq (e.trans i) = bank q b (markerBits b) (workspace m) from split_bank b _ fit] at moved
  exact moved

def word (q m : ℕ) : Word (width q m) :=
  V19OpcodeBoundariesPhysical.word q m ++ middle q m ++ V19OpcodeBoundariesPhysical.word q m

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
  simp only [word,List.length_append,middle,stable,V19CHVStartupWirePadding.padWord_length]
  have scan := V19OpcodeBoundariesPhysical.word_length q m
  have main := V19AdaptiveOpcodeSlots.word_length q m
  omega

theorem accepted_forward {input : Message} {b : Block} (ok : V19GateStream.decode input = some b)
    (s : ℕ) {m : ℕ} (fits : input.length ≤ m) :
    let tape := V19AdaptiveGatePayload.bytes m (V19AdaptiveGatePayload.payload b.qubits input)
    run (word (b.qubits+s) m) * J[b.qubits+s,tape,zeros m] =
      J[b.qubits+s,tape,zeros m] * run (V19CHVStartupWirePadding.padWord s b.forward) := by
  obtain ⟨tail,actual⟩ := V19AdaptiveGatePayload.padded_forward ok s fits
  exact executes _ _ tail actual

end
end OwfCommit.V19AdaptivePhysicalStream
