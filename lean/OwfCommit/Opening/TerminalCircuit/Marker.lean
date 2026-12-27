import OwfCommit.Opening.TerminalCircuit.Pack
import OwfCommit.Simulation.Coherent.Compute

/-! The classical full-verification and bit-record routine is evaluated
reversibly, preserving every amplitude of the original response word. -/
namespace OwfCommit.TerminalCircuitMarker

open ClassicalInteraction Matrix ProverResponseLaw SimulatorCost FiniteGateSet
open TerminalCircuitArm (Arm Coord desc desc_inj desc_length)
open StackProgramCode (Word)
open VerifierInputWalk (Steps)
open CoherentSimulationShape (bits of_bits zeroes zeroes_add)
open CoherentSimulationPlace (Map Sync finish)
open CoherentSimulationScatter (transfer)
open CircuitWiring (rename)
open StackProgramCompose (Outputs)
open UniformWordMachine (Machine)
open ReversibleOWF (qubits capacity registers compileAtWidth)
open TerminalCircuitPack (index desc_index slot desc_slot disjoint)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 2200

variable {p : ℕ} (a : Arm p) (M : Machine) (header : Word)

def data (i : Coord a.q) : Word := desc i ++ header

def width := a.q + header.length

theorem data_length (i : Coord a.q) : (data a header i).length = width a header := by
  simp [data,width]

def Ready : Prop := ∀ i : Coord a.q,
  Outputs M (width a header) (GateStream.unary (width a header) ++ data a header i)
    (List.ofFn (a.mark i))

def scratch (M : Machine) (n : ℕ) :=
  (M.fuel n+1) * ReversibleTransducerStep.width M.program (capacity M n)

def suffix (y : Bits a.flags) : Word :=
  header ++ zeroes (scratch M (width a header)) ++ List.ofFn y ++ [false]

def size := a.q + a.spare + (header.length + scratch M (width a header) + a.flags + 1)

local notation "nBits" => width a header
local notation "rest" => header.length + scratch M nBits + a.flags + 1
local notation "qBits" => size a M header

theorem length_suffix (y : Bits a.flags) : (suffix a M header y).length = rest := by
  simp [suffix,Nat.add_assoc]

def embed (y : Bits a.flags) : Coord (a.q+a.spare) ↪ Coord qBits :=
  slot (a.q+a.spare) qBits (suffix a M header y) (by rw [length_suffix]; rfl)

theorem desc_embed (y : Bits a.flags) (i : Coord (a.q+a.spare)) :
    desc (embed a M header y i) = desc i ++ suffix a M header y :=
  desc_slot _ _ _

theorem embed_sep (y z : Bits a.flags) (ne : y ≠ z) (i j : Coord (a.q+a.spare)) :
    embed a M header y i ≠ embed a M header z j := by
  apply disjoint
  intro h
  exact ne (List.ofFn_injective (List.append_cancel_left (List.append_cancel_right h)))

def plan : Map := .use a.q (.skip a.spare (.use rest .stop))

theorem plan_width : (plan a M header).width = qubits M nBits a.flags := by
  change a.q + (rest + 0) = nBits + scratch M nBits + a.flags + 1
  unfold width
  omega

theorem plan_span : (plan a M header).span ≤ qBits := by
  change a.q + (a.spare + (rest + 0)) ≤ a.q + a.spare + rest
  omega

def compute : Steps qBits :=
  rename ((plan a M header).wire (plan_width a M header) (plan_span a M header))
    (compileAtWidth M nBits a.flags)

def state (y : Bits a.flags) : Coord a.q ↪ Coord qBits :=
  (ArgumentImplementationPad.position a.q a.spare).trans (embed a M header y)

theorem desc_state (y : Bits a.flags) (i : Coord a.q) :
    desc (state a M header y i) = desc i ++ zeroes a.spare ++ suffix a M header y := by
  rw [state,Function.Embedding.trans_apply,desc_embed,TerminalCircuitArm.desc_position]
  rfl

def key (i : Coord a.q) : Bits nBits := bits _ (data a header i)

def reg (i : Coord a.q) (y : Bits a.flags) :=
  registers M nBits a.flags (key a header i) y

theorem desc_reg (i : Coord a.q) (y : Bits a.flags) :
    List.ofFn (reg a M header i y) = desc i ++ suffix a M header y := by
  rw [reg,CoherentSimulationCompute.asList,key,of_bits (data_length a header i)]
  simp only [data,suffix,scratch,List.append_assoc]

theorem sync (i : Coord a.q) (x y : Bits a.flags) :
    Sync (plan a M header) (List.ofFn (reg a M header i x)) (List.ofFn (reg a M header i y))
      (desc (state a M header x i)) (desc (state a M header y i)) := by
  have lo := ((finish []).part _ _ (length_suffix a M header x)
    (length_suffix a M header y)).gap (zeroes a.spare) (CoherentSimulationShape.zeroes_len _)
  have full := lo.part (desc i) (desc i) (desc_length i) (desc_length i)
  rw [desc_reg,desc_reg,desc_state,desc_state]
  simpa only [plan,List.append_nil,List.append_assoc] using full

theorem apply_bit (ok : Ready a M header) (i : Coord a.q) (j : Coord qBits) :
    run (compute a M header) j (state a M header (fun _ => false) i) =
      if j = state a M header (a.mark i) i then 1 else 0 := by
  have out := ok i
  have valid : Outputs M nBits (UniformInverter.inputWord nBits (key a header i)) (List.ofFn (a.mark i)) := by
    rw [UniformInverter.inputWord,key,of_bits (data_length a header i)]
    exact out
  refine transfer (x := reg a M header i (fun _ => false)) (y := reg a M header i (a.mark i))
    (a := state a M header (fun _ => false) i) (b := state a M header (a.mark i) i)
    (sync a M header i _ _) (plan_width a M header) (plan_span a M header)
    (compileAtWidth M nBits a.flags) ?_ j
  intro z
  simpa only [reg,Bool.false_xor] using! CoherentSimulationCompute.decoded M _ _ valid (fun _ => false) z

open private OwfCommit.NativeResponseSectors.multiply_insert from OwfCommit.Extraction.NativeResponseSectors
open private OwfCommit.NPLocalResponse.insert_comp from OwfCommit.Arguments.Provers.LocalResponse
open EdgeDephasing (selectionProjector)

theorem factor (ok : Ready a M header) :
    run (compute a M header) * insert (state a M header (fun _ => false)) =
      ∑ y : Bits a.flags,
        insert (state a M header y) * selectionProjector (fun i => decide (a.mark i = y)) := by
  ext j i : 1
  rw [OwfCommit.NativeResponseSectors.multiply_insert,apply_bit a M header ok,Matrix.sum_apply]
  simp only [selectionProjector,Matrix.mul_diagonal,decide_eq_true_eq]
  rw [Finset.sum_eq_single (a.mark i)]
  · simp [ProverResponseLaw.insert]
  · intro b _ eb
    simp [Ne.symm eb]
  · simp

theorem columns (ok : Ready a M header) :
    run (compute a M header) * insert (state a M header (fun _ => false)) =
      ∑ y : Bits a.flags, insert (embed a M header y) *
        (ArgumentImplementationPad.matrix a.q a.spare * selectionProjector (fun i => decide (a.mark i = y))) := by
  rw [factor a M header ok]
  apply Finset.sum_congr rfl
  intro y _
  rw [state,← OwfCommit.NPLocalResponse.insert_comp,Matrix.mul_assoc]
  rfl

end
end OwfCommit.TerminalCircuitMarker
