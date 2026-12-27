import OwfCommit.Circuits.Frontier.Channels
import OwfCommit.Circuits.Simulation.SimulatorReconstruct
import OwfCommit.Circuits.GateLists.GatesUniform
import OwfCommit.Circuits.Uniform.CanonicalBytes
import OwfCommit.Circuits.Turing.MathlibTMNetworks

/-!
# From a pair of finite layout generators to a single TM0 gate tape

Run both classical decoders as total functions on all binary words.
Generate the full addressed circuit in wiring order, including the case
of several active locations per sweep. Even for an ill-formed query,
the result is a well-formed tape. No quantum register is an input.
-/
namespace OwfCommit.PrintedCircuit

open CircuitSimulatorDriver (Decoder Driver Describes)
open CanonicalCircuit (Packet readCircuit readCircuit_eq)
open CircuitGates (Circuit commands_of_access)
open CircuitSimulatorMask (Access request)
open UniformTuringMachine (Polynomial computes_iff)
open WordAlgorithmCalc (Computes Fits identity)
open WordAlgorithmGrowth (self Poly)
open WordAlgorithmJoin (digits)
open WordAlgorithmFlush (fits_of_computes)
open VerifierInputField (after suffix first flag)
open WordAlgorithmFrame (leading)
open WordAlgorithmScan (prefixLen)
open FrontierCircuit (placedArray)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 820000
set_option maxRecDepth 2900

theorem run (D : Decoder) : Computes List.length id D.run :=
  CircuitBoolean.Direct.uniform (f := D.run)
    ⟨D.layout,D.generator,D.emits,fun _ => rfl⟩ |>.computes

private theorem first_eq (v : Message) : flag v = v.headD false := by
  cases v with
  | nil => rfl
  | cons b t => cases b <;> rfl

variable (D : Driver)

def width (w : Message) : ℕ := leading (D.shape.run w)

def depth (w : Message) : ℕ := (after (D.shape.run w)).length

def grid (w : Message) : Circuit (width D w) :=
  D.build w (width D w) (depth D w)

theorem shape : Computes List.length id (digits (width D)) ∧
    Computes List.length id (digits (depth D)) :=
  ⟨prefixLen (self _) (run D.shape),HonestImplementationBits.len (self _) (suffix (self _) (run D.shape))⟩

theorem access : Access List.length id (grid D) := by
  intro Y f p v k g b input _ pub idx gate
  let w := fun y => request (f y) (k y).val (g y) (b y)
  have code : Computes p v w :=
    WordAlgorithmPair.mk input idx (WordAlgorithmSlice.join input pub gate)
  have enabled := code.seq (((run D.enable).restrict w).raise (fits_of_computes code input))
  exact (first input enabled).output fun _ => congrArg (fun z => [z]) (first_eq _)

def packet (w : Message) : Packet := ⟨width D w,(grid D w).word⟩

def emit (w : Message) := (packet D w).code

theorem prints : Computes List.length id (emit D) := by
  have input : Fits List.length (id : Message → Message) := self _
  obtain ⟨Q,T⟩ := shape D
  exact WordAlgorithmPair.mk input Q
    (commands_of_access (C := grid D) input Q T (access D))

theorem tm0 : Polynomial List.length id (emit D) :=
  (computes_iff _).mpr (prints D)

theorem size : Poly List.length (fun x => (emit D x).length) :=
  fits_of_computes (prints D) (self _)

theorem read (w : Message) :
    readCircuit (emit D w) = some ⟨width D w,placedArray (grid D w)⟩ := by
  rw [emit,readCircuit_eq,CanonicalCircuit.decode_code,Option.map_some,Packet.placed,
    Packet.circuit_eq]
  rfl

theorem described {X : Type} {u : X → Message} {q : X → ℕ} {C : ∀ x, Circuit (q x)}
    (H : Describes D u C) (x : X) :
    packet D (u x) = ⟨q x,(C x).word⟩ :=
  congrArg (fun p : Σ n, Circuit n => (⟨p.1,p.2.word⟩ : Packet)) (H.reconstruct x)

end
end OwfCommit.PrintedCircuit
