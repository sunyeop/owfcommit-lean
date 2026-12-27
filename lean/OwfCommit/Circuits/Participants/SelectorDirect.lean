import OwfCommit.Circuits.Participants.SelectorCompute

/-!
# NAND layouts for the complete control of an array

The switch-address port has the same size at every position. One
transducer on unary n can therefore describe both boot and call arrays,
their headers and all switch-control layouts, before any query arrives.
-/

namespace OwfCommit.CircuitSelector

open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin (digits size plus number)
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmPair (pack)
open WordAlgorithmSlice (joinWords join)
open CircuitBoolean (Clock Direct Uniform)
open CircuitSimulatorMask (request request_length)
open CircuitSimulatorDriver (Decoder)
open StackProgramCompose (Outputs)
open StackProgramUnary (ones)
open UniformWordMachine (Machine)
open FiniteGateSet (Local)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 2100

/-- Capacity before the end marker. It includes the index, the public
input, the gate type, its operands and the direction. -/
def capacity (l Q : ℕ) := Q + 2*l + 3*Q + 6

def address {Q : ℕ} (w : Message) (k : Fin Q) (g : Local Q) (b : Bool) :=
  Clock.pad (capacity w.length Q) (request w k.val g b)

@[simp] theorem address_length {Q : ℕ} (w : Message) (k : Fin Q) (g : Local Q) (b : Bool) :
    (address w k g b).length = capacity w.length Q + 1 :=
  Clock.pad_length _ _

theorem address_decode {Q : ℕ} (w : Message) (k : Fin Q) (g : Local Q) (b : Bool) :
    CircuitNP.decode (address w k g b) = request w k.val g b := by
  rw [address,Clock.decode_pad,List.take_of_length_le]
  exact (request_length w k.val g b).trans (by unfold capacity; omega)

private theorem padded {f : Message → Message} (h : Uniform f) :
    Uniform (fun w => f (CircuitNP.decode w)) := by
  have F : Fits List.length (id : Message → Message) := self _
  have v := MachineNP.Prepare.decode F (identity _ _)
  exact CircuitBoolean.of_computes
    (v.seq ((h.computes.restrict CircuitNP.decode).raise (fits_of_computes v F)))

structure Controls where
  status : Decoder
  switches : Decoder

namespace Controls

variable (D : Controls)

/-- Two complete transducers, with output layouts generated from input
length alone. -/
theorem direct : Direct D.status.run ∧ Direct D.switches.run :=
  ⟨⟨D.status.layout,D.status.generator,D.status.emits,fun _ => rfl⟩,
    ⟨D.switches.layout,D.switches.generator,D.switches.emits,fun _ => rfl⟩⟩

structure Describes (w : Message) (j : Job) : Prop where
  header : D.status.run w = j.header
  enable : ∀ (k : Fin j.limit) (g : Local j.limit) (b : Bool),
    D.switches.run (address w k g b) = [j.circuit.enabled k g b]

theorem generate {X : Type} {u : X → Message} {J : X → Job}
    (F : Fields (fun x => (u x).length) u J) :
    ∃ D : Controls, ∀ x, D.Describes (u x) (J x) := by
  have input : Fits (fun x => (u x).length) u := self _
  obtain ⟨f,H,h⟩ := CircuitSimulatorMask.extension (F.header input)
  obtain ⟨g,G,k⟩ := CircuitSimulatorMask.access
    (u := u) (w := fun x => (J x).steps) (t := fun x => (J x).limit) (F.commands input)
  obtain ⟨s,rfl⟩ := Decoder.of_uniform H
  obtain ⟨t,ht⟩ := Decoder.of_uniform (padded G)
  refine ⟨⟨s,t⟩,fun x => ⟨h x,?_⟩⟩
  intro i l b
  change t.run _ = _
  rw [ht]
  simpa only [address_decode,Job.circuit] using
    (show g (CircuitNP.decode (address (u x) i l b)) = _ by rw [address_decode]; exact k x i l b)

variable {X : Type} {r l q : X → ℕ} {u : X → Message}

def layout (l Q : ℕ) := joinWords (D.status.layout l).encode
  (D.switches.layout (capacity l Q+1)).encode

private theorem describe (d : Decoder) (F : Fits r u) (L : Computes r u (digits l)) :
    Computes r u (fun x => (d.layout (l x)).encode) :=
  L.seq (WordAlgorithmInvoke.computes d.generator (WordAlgorithmJoin.fit.mpr (size F L))
    (size F L) (fun x => d.emits (l x)))

theorem layout_computes (F : Fits r u) (L : Computes r u (digits l))
    (Q : Computes r u (digits q)) :
    Computes r u (fun x => D.layout (l x) (q x)) := by
  have two := WordAlgorithmMul.times F (number F 2) L
  have three := WordAlgorithmMul.times F (number F 3) Q
  have n := plus F (plus F (plus F (plus F Q two) three) (number F 6)) (number F 1)
  exact join F (describe D.status F L) (describe D.switches F n)

/-- Charge a full layer-by-layer evaluation as well as all generation,
input, and output costs. -/
def work (d : Decoder) (m : ℕ) := d.cost m + (d.layout m).wireCount^2

theorem layer_bound (d : Decoder) (m : ℕ) :
    d.cost m + ∑ i, (((d.layout m).net i).1+1)^2 ≤ work d m := by
  apply Nat.add_le_add_left
  let wires := fun i => ((d.layout m).net i).1 + 1
  have component (i) : wires i ≤ (d.layout m).wireCount :=
    Finset.single_le_sum (f := wires) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  calc
    _ ≤ ∑ i, wires i * (d.layout m).wireCount :=
      Finset.sum_le_sum fun i _ => by rw [pow_two]; exact Nat.mul_le_mul_left _ (component i)
    _ = _ := by rw [← Finset.sum_mul,pow_two]; rfl

theorem work_poly (d : Decoder) (L : Poly r l) : Poly r (fun x => work d (l x)) := by
  have wires : Poly r (fun x => (d.layout (l x)).wireCount) :=
    (L.fuel d.generator).mono fun x => d.wires_le _
  exact ((d.budget_poly L).mono (fun _ => d.cost_le le_rfl)).add (wires.pow 2)

/-- Charge even disabled locations and the full rectangular scan, including
addresses rejected for equal operands. The argument port and each address
port are read and padded separately. -/
def charge (l Q : ℕ) :=
  2*l + 2*Q + work D.status l +
    Q*(10*(Q+1)^3) * (1 + 2*(capacity l Q+1) + work D.switches (capacity l Q+1))

theorem polynomial (L : Poly r l) (Q : Poly r q) : Poly r (fun x => D.charge (l x) (q x)) := by
  have start := (((const r 2).mul L).add ((const r 2).mul Q)).add (work_poly D.status L)
  have sites := Q.mul ((const r 10).mul ((Q.add (const r 1)).pow 3))
  have args := (((Q.add ((const r 2).mul L)).add ((const r 3).mul Q)).add
    (const r 6)).add (const r 1)
  exact start.add (sites.mul (((const r 1).add ((const r 2).mul args)).add
    (work_poly D.switches args)))

end Controls

end
end OwfCommit.CircuitSelector
