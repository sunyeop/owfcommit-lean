import OwfCommit.Circuits.Participants.Selector
import OwfCommit.Circuits.Participants.Verifier

/-!
# Work of a single verifier call

The charge counts the generator, the header, and a separate NAND
evaluation for every location in every sweep, disabled locations
included. The allowance also covers the original packet parser and
reader, allocation and disposal of the array, one measurement per
environment qubit, writing and reading its classical bit, and a bounded
scan of the reader's output. The terms are deliberately conservative.
-/
namespace OwfCommit.CircuitVerifierCost

open CircuitModel (Network Port Interface call)
open CircuitSelector (Source Tables Controls address capacity)
open CircuitSimulatorDriver (Decoder)
open CircuitGates (Location wiring)
open WordAlgorithmGrowth
open StackProgramUnary (ones)
open AdaptiveVerifierQuery (Query)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxRecDepth 2200

def layers (D : Decoder) (n : ℕ) :=
  D.cost n + ∑ i, (((D.layout n).net i).1+1)^2

def switchCost {Q : ℕ} (D : Controls) (w : Message) (i : Fin Q) (a : Location Q) :=
  let l := (address w i a.1 a.2).length
  1 + 2*l + layers D.switches l

def tableCost (D : Controls) (w : Message) (Q : ℕ) :=
  2*w.length + 2*Q + layers D.status w.length +
    ∑ i : Fin Q, ((wiring Q).map (switchCost D w i)).sum

private theorem map_bound {α : Type} (l : List α) (f : α → ℕ) (c : ℕ)
    (h : ∀ i, f i ≤ c) : (l.map f).sum ≤ l.length*c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (h _)

theorem switch_bound {Q : ℕ} (D : Controls) (w : Message) (i : Fin Q) (a : Location Q) :
    switchCost D w i a ≤
      1 + 2*(capacity w.length Q+1) + Controls.work D.switches (capacity w.length Q+1) := by
  simp only [switchCost,CircuitSelector.address_length]
  exact Nat.add_le_add le_rfl (Controls.layer_bound ..)

theorem table_bound (D : Controls) (w : Message) (Q : ℕ) :
    tableCost D w Q ≤ D.charge w.length Q := by
  let slot := 1 + 2*(capacity w.length Q+1) + Controls.work D.switches (capacity w.length Q+1)
  apply Nat.add_le_add (Nat.add_le_add le_rfl (Controls.layer_bound ..))
  calc
    _ ≤ ∑ _ : Fin Q, (wiring Q).length * slot :=
      Finset.sum_le_sum fun i _ => map_bound _ _ _ (switch_bound D w i)
    _ = (D.array w Q).size * slot := by simp [CircuitGates.Circuit.size,Controls.array,Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ (D.array w Q).size_le

variable (B : Network) (T : Tables)

def key (s d : ℕ) (w : Message) := (Source.network B).key ⟨s,d,w⟩

def selectorCost (s d : ℕ) (w : Message) :=
  T.generator.fuel s + tableCost T.boot (ones s) (B.gates.limit s) +
    tableCost T.call (key B s d w) (B.gates.limit s)

theorem selector_bound (s d : ℕ) (w : Message) :
    selectorCost B T s d w ≤ T.budget (Source.network B) s := by
  have boot := table_bound T.boot (ones s) (B.gates.limit s)
  have port := table_bound T.call (key B s d w) (B.gates.limit s)
  rw [show (ones s).length = s from List.length_replicate] at boot
  rw [key,Source.key_length] at port
  exact Nat.add_le_add (Nat.add_le_add le_rfl boot) port

theorem active_bound (s d : ℕ) (w : Message) :
    (T.call.array (key B s d w) (B.gates.limit s)).word.length ≤ B.sites s :=
  (CircuitGates.Circuit.word_length_le _).trans (CircuitGates.Circuit.size_le _)

/-- These counts use the exact table entries. A rejected packet incurs
the whole scan even though its active gate list is empty. -/
theorem rejected {B : Network} {T : Tables} (h : T.Implements (Source.network B)) (s d : ℕ) (w : Message)
    (bad : B.denote.load s d w = none) :
    (T.call.array (key B s d w) (B.gates.limit s)).word = [] ∧
      ∀ i : Fin (B.gates.limit s), ∀ a : Location (B.gates.limit s),
        T.call.switches.run (address (key B s d w) i a.1 a.2) = [false] := by
  let x : Source.Query := ⟨s,d,w⟩
  have off := h.rejected x (by rw [h.invoke_eq]; exact bad)
  refine ⟨?_,fun i a => off.2 i a.1 a.2⟩
  have good := (h.load x).good
  have fail : ¬ ((Source.network B).load x).Good := by
    rw [← good,h.accepted,h.invoke_eq]
    change ¬ (B.denote.load s d w).isSome = true
    simp [bad]
  change (T.call.array ((Source.network B).key x) ((Source.network B).load x).limit).word = []
  rw [(h.load x).array_eq,CircuitSelector.Job.circuit,CircuitGates.place_take,
    CircuitSelector.Job.steps,dite_eq_right fail,List.take_nil]

private theorem cast_env {a b : ℕ} (h : a = b) (v : Port a) : (h ▸ v : Port b).env = v.env := by
  subst b
  rfl

theorem selected_env (s d : ℕ) (w : Message) :
    (B.denote.select s d w).1.env ≤ B.gates.limit s := by
  unfold Interface.select
  cases h : B.denote.load s d w with
  | none => exact Nat.zero_le _
  | some v =>
    change call (B.gates.limit s) d (B.output s w) = some v at h
    rw [← CircuitSelector.invoke_eq,CircuitSelector.Job.select] at h
    split at h
    · rename_i good
      have width := CircuitSelector.Job.width _ good
      obtain rfl := Option.some.inj h
      dsimp only
      rw [cast_env,CircuitSelector.Job.port_env,CircuitSelector.Job.env,ite_eq_left good]
      exact (Nat.sub_le ..).trans width
    · contradiction

def parseCost (s : ℕ) (w : Message) :=
  (B.output s w).elim 0 (fun v => (GateStream.decodeMetered v).2)

theorem parse_bound (s : ℕ) (w : Message) :
    parseCost B s w ≤ 20*(B.gates.generator.fuel s+1)^2 := by
  unfold parseCost
  cases h : B.output s w with
  | none => exact Nat.zero_le _
  | some v => exact B.parser_bound _ _ _ h

def packetCost (s d : ℕ) (w : Message) :=
  (B.gates.cost s+B.gates.layerWork s) + (B.reader.cost s+B.reader.layerWork s) +
    (T.call.array (key B s d w) (B.gates.limit s)).size + parseCost B s w

theorem packet_bound (s d : ℕ) (w : Message) :
    packetCost B T s d w ≤ B.budget s :=
  Nat.add_le_add (Nat.add_le_add le_rfl (CircuitGates.Circuit.size_le _)) (parse_bound ..)

/-- Pay for the entire array and reader even if a phase requires only a
terminal discard. Neither the length of the packet nor the number of
possible measurement outcomes multiplies the time per branch. -/
def callCost (s d : ℕ) (w : Message) :=
  let e := (B.denote.select s d w).1.env
  packetCost B T s d w + selectorCost B T s d w +
    (2*B.gates.limit s + e + (2*e+1) + 2*(B.reader.limit s+1))

def unitCost (s : ℕ) :=
  B.budget s + T.budget (Source.network B) s +
    (5*B.gates.limit s + 1 + 2*(B.reader.limit s+1)) + (2*s+1)

theorem call_bound (s d : ℕ) (w : Message) :
    callCost B T s d w ≤ unitCost B T s := by
  apply le_trans _ (Nat.le_add_right ..)
  apply Nat.add_le_add (Nat.add_le_add (packet_bound ..) (selector_bound ..))
  have le := selected_env B s d w
  omega

theorem unit_poly {B : Network} {T : Tables} (h : T.Implements (Source.network B)) :
    Poly id (unitCost B T) := by
  have work := B.polynomial.add h.polynomial
  have ports := (((const id 5).mul B.gates.limit_poly).add (const id 1)).add
    ((const id 2).mul (B.reader.limit_poly.add (const id 1)))
  exact (work.add ports).add (((const id 2).mul (self id)).add (const id 1))

end
end OwfCommit.CircuitVerifierCost
