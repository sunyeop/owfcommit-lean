import V19NPRegisteredOpening
import V19NPCodecBounds
import V19NPLeafWidth
import V19NativeSenderEncoding

/-! The streaming sender uses the binary encoding of a classical row
with independently specified wire and memory widths. An interpreter
certifies the actual send and opening operations on its encoded registers. -/
namespace OwfCommit.V19NPEncodedProgram
open ClassicalInteraction ArgumentReduction ProverInstruments NativeSenderOpening Filter
open V19NPRowCodec V19NPRowRegister V19NPReachableRows
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 900000

structure Widths (C : Type) where
  codec : ControlCodec C
  message : ℕ
  control : ℕ

variable {K : ReductionModel} {R : Relation} {d : ℕ → ℕ} {F : NativeTargetHash.Family}
  (U : Family R) (D : WitnessPreservingReduction K R)
  (gens : U.Program → ℕ → V19NPGenerator.Generator R)
  (lengths : ∀ A, ∃ c k : ℕ, ∀ n, (gens A n).width ≤ c*(n+1)^k)
  (key : V19Grid.KeyWire F) (f : FunctionFamily d) (A : U.Program) (n : ℕ)
  (W : Widths (U.Control A n))
local notation "wire" => V19PublicTheorem.protocol key f
local notation "family" => V19NPGenerator.install U gens
local notation "slotCount" => V19NPGenerator.slots U gens D lengths A n
local notation "slotBits" => V19NPGenerator.coinCount U gens D lengths A n

def rowWidth := V19NPCodecBounds.addressWidth (gens A n).width (V19NPGenerator.vertices U gens D lengths A n)
  (SequentialSoundness.logSquaredRounds n) (Nat.clog 2 ((gens A n).memory+1)) ((wire).rounds n) W.message W.control

local notation "capacity" => rowWidth U D gens lengths key f A n W
local notation "T" => bounded (address W.codec) capacity
local notation "live" => V19UniformPublicStop.live key f wire n

def sender : Circuit := V19NPRegisteredOpening.circuit U A n T D gens lengths key f

structure Bounds : Prop where
  messages : Nonempty (V19NPCodecBounds.WireBounds U D A wire n gens W.message)
  controls : Nonempty (V19NPCodecBounds.ControlBounds U D A wire n gens W.codec W.control)

/-- The conditional state retains exactly the input generator's memory
dimension on every measured path. -/
theorem generated_dimension {R : Relation} (g : V19NPGenerator.Generator R)
    (x : RelationExecution.FalseSample R) (h : x ∈ g.law.support) : x.prover.dim = g.memory := by
  rw [V19NPGenerator.Generator.law,PMF.mem_support_map_iff] at h
  obtain ⟨t,_,rfl⟩ := h
  rfl

theorem covers (B : Bounds U D gens key f A n W) : V19NPRegisteredOpening.Covers U A n T D gens key f := by
  obtain ⟨wireBounds⟩ := B.messages
  obtain ⟨controlBounds⟩ := B.controls
  intro r reached
  exact ⟨V19NPCodecBounds.address_fits_from_primitives U D A wire n gens lengths W.codec (Nat.clog 2 ((gens A n).memory+1)) W.message W.control
    wireBounds controlBounds (fun x hx => by rw [generated_dimension _ x hx]) r reached,dim_pos U D A wire n gens r reached⟩

theorem gap (B : Bounds U D gens key f A n W) :
    (test (sender U D gens lengths key f A n W) wire n live).signedGap wire n =
      V19NPStreamReduction.expectedGap D U gens lengths key f A n :=
  V19NPRegisteredOpening.gap_eq U A n T D gens lengths key f (covers U D gens lengths key f A n W B)

/-- The terminal output width counts both the live and rejection sectors. -/
theorem output_qubits (responseBits memoryBits : ℕ)
    (work : ∀ r : (T).Key, V19NPLeafWidth.rowWorkspace family A wire n T r ≤ 2^responseBits)
    (initial : (gens A n).memory ≤ 2^memoryBits) :
    Nat.clog 2 (sender U D gens lengths key f A n W).output ≤
      max (slotBits + capacity + responseBits + 3) memoryBits + 1 :=
  V19NPLeafWidth.registered_output_qubits family A wire n (address W.codec) capacity slotCount slotBits responseBits
    (gens A n).memory memoryBits (Nat.le_refl _) work initial

variable (J : Interpreter)

/-- One registered program suffices at every fixed precision when its
instructions exactly realize the source operations on encoded states. -/
structure Compilation where
  widths : ∀ A n, Widths (U.Control A n)
  program : U.Program → J.Program
  bounds : ∀ A, ∀ᶠ n in atTop, Bounds U D gens key f A n (widths A n)
  operations : ∀ A, ∀ᶠ n in atTop, Nonempty (V19NativeSenderEncoding.Encoding
    (sender U D gens lengths key f A n (widths A n)) (J.circuit wire (program A) n))

variable (C : Compilation U D gens lengths key f J)

theorem Compilation.gap (A : U.Program) :
    ∀ᶠ n in atTop, (test (J.circuit wire (C.program A) n) wire n (V19UniformPublicStop.live key f wire n)).signedGap wire n =
      V19NPStreamReduction.expectedGap D U gens lengths key f A n := by
  filter_upwards [C.bounds A,C.operations A] with n hb h
  obtain ⟨H⟩ := h
  exact (H.gap wire n (V19UniformPublicStop.live key f wire n)).trans (V19NPEncodedProgram.gap U D gens lengths key f A n _ hb)

end
end OwfCommit.V19NPEncodedProgram
