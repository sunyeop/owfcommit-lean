import OwfCommit.Circuits.Printing.Generator
import OwfCommit.Circuits.Printing.Channel

/-!
# Reading one single circuit for an entire graph simulation

The public count p determines the private port. All further wires start
at zero and are discarded only at the end. The proof includes the size
of the native list of placed gates and the number of physical qubits.
-/
namespace OwfCommit.PrintedCircuit

open ClassicalInteraction SequentialVerifier
open Cslib.Quantum (Circuit)
open CanonicalCircuit (readCircuit readCircuit_eq decode_code Packet)
open CircuitSimulator (Algorithm)
open CircuitSimulatorTrace (wires)
open FrontierCircuit (alphabet interpret)
open WordAlgorithmGrowth (Poly)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 2800

abbrev Device (p : ℕ) := Σ l, Circuit (p+l)

def alignAll (p : ℕ) (C : Σ q, Circuit q) : Option (Device p) :=
  if h : p ≤ C.1 then
    some ⟨C.1-p,cast (congrArg Circuit (Nat.add_sub_of_le h).symm) C.2⟩
  else none

theorem alignAll_eq (p l : ℕ) (C : Circuit (p+l)) :
    alignAll p ⟨p+l,C⟩ = some ⟨l,C⟩ := by
  unfold alignAll
  simp only [Nat.le_add_right,dite_eq_left]
  apply congrArg some
  apply Sigma.ext (Nat.add_sub_cancel_left p l)
  exact cast_heq (congrArg Circuit (Nat.add_sub_of_le (Nat.le_add_right p l)).symm) C

def parse (p : ℕ) (s : Message) := (readCircuit s).bind (alignAll p)

def runAll (p : ℕ) (s : Message) : Option (Instrument Unit (2^p)) :=
  (parse p s).map (fun C => channel p C.1 C.2)

theorem parse_packet {p : ℕ} (U : Flat p) :
    parse p U.packet.code = some ⟨U.extra,interpret U.word⟩ := by
  rw [parse,readCircuit_eq,decode_code,Option.map_some,Packet.placed,Packet.circuit_eq,
    Option.bind_some]
  exact alignAll_eq _ _ _

theorem eval_packet {p r : ℕ} (U : Flat p) (ρ : JointOperator (2^p) r) :
    (runAll p U.packet.code).map (fun I => I.branch () ρ) = some (U.apply ρ) := by
  rw [runAll,parse_packet,Option.map_some,Option.map_some,channel_apply]
  rfl

variable (B : Algorithm)

theorem flat_eq (x : Instance) {r : ℕ} (ρ : JointOperator (2^wires x.d) r) :
    (flat B x).apply ρ = (B.graph x.n x.h x.graph x.d).branch () ρ := by
  rw [flat,Block.exact,List.map_map,Algorithm.graph,List.ofFn_eq_map]
  rfl

theorem joint_single (x : Instance) {r : ℕ} (ρ : JointOperator (2^wires x.d) r) :
    (runAll (wires x.d) (single B x)).map (fun I => I.branch () ρ) =
      some ((B.graph x.n x.h x.graph x.d).branch () ρ) := by
  rw [single,eval_packet,flat_eq]

def Implements (W : Writer) : Prop :=
  ∀ x : Instance,
    let s := W.output x.input
    ∃ (l : ℕ) (C : Circuit (wires x.d+l)),
      readCircuit s = some ⟨wires x.d+l,C⟩ ∧
      Circuit.IsOver alphabet C ∧ wires x.d+l+C.length+2 ≤ s.length ∧
      ∀ {r : ℕ} (ρ : JointOperator (2^wires x.d) r),
        (channel (wires x.d) l C).branch () ρ = (B.graph x.n x.h x.graph x.d).branch () ρ

theorem implements (W : Writer) (e : ∀ x : Instance, W.output x.input = single B x) :
    Implements B W := by
  intro x s
  let U := flat B x
  have E : s = U.packet.code := e x
  refine ⟨U.extra,interpret U.word,?_,FrontierCircuit.isOver _,?_,?_⟩
  · rw [E,readCircuit_eq,decode_code,Option.map_some,Packet.placed,Packet.circuit_eq]
    rfl
  · rw [E]
    have h := U.packet.size
    rw [Packet.circuit_eq] at h
    exact h
  · intro r ρ
    rw [channel_apply]
    exact flat_eq B x ρ

theorem Implements.joint {W : Writer} (h : Implements B W) (x : Instance) {r : ℕ}
    (ρ : JointOperator (2^wires x.d) r) :
    (runAll (wires x.d) (W.output x.input)).map (fun I => I.branch () ρ) =
      some ((B.graph x.n x.h x.graph x.d).branch () ρ) := by
  obtain ⟨l,C,e,_,_,a⟩ := h x
  rw [runAll,parse,e,Option.bind_some,alignAll_eq,Option.map_some,Option.map_some,a]

theorem Writer.size_bound (W : Writer) :
    Poly Instance.size (fun x => (W.output x.input).length) :=
  W.bound.compose (a := Instance.input) Instance.input_size

theorem uniform_graph : ∃ W : Writer, Implements B W := by
  obtain ⟨W,e⟩ := single_writer B
  exact ⟨W,implements B W e⟩

end
end OwfCommit.PrintedCircuit
