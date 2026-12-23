import V19NativeGateCall
import V19NativeGateBounds
import V19NativeCallObservation

/-! One generated gate call on the live register, from the classical query
to every Kraus slice of the original measured environment. -/
namespace OwfCommit.V19PhysicalGateCall

open ClassicalInteraction Matrix SimulatorCost V19FiniteGateSet
open V19OpeningControlledGate (Word)
open V19GateStream (Block)
open V19SharedOpeningProgram (Hardware)
open V19GateStreamPaddingOpening (load Loaded)
open V19NativeGateCallLayout (capacity cap)
open V19NativeCallObservation (selected compress)
open V19GateStreamPaddingObservation (loaded_layout observedSlice)
open HonestArgumentCost (Polynomial)
open private OwfCommit.V19HonestTapeCost.Poly.mono OwfCommit.V19HonestTapeCost.Poly.constant
  OwfCommit.V19HonestTapeCost.Poly.add OwfCommit.V19HonestTapeCost.Poly.mul from V19HonestTapeCost
local notation "polyAdd" => OwfCommit.V19HonestTapeCost.Poly.add
local notation "polyMul" => OwfCommit.V19HonestTapeCost.Poly.mul
local notation "polyConst" => OwfCommit.V19HonestTapeCost.Poly.constant
local notation "polyMono" => OwfCommit.V19HonestTapeCost.Poly.mono

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

def lower (H : Hardware) (n d : ℕ) := V19NativeGateValidation.minimum (capacity H.gates n) d

abbrev width (H : Hardware) (n d q : ℕ) := V19NativeGateCallLayout.total H.gates n q (lower H n d)

noncomputable section

def word (H : Hardware) (n d q : ℕ) : Word (width H n d q) := V19NativeGateCall.word H.gates n q (lower H n d)

def bank (H : Hardware) (n d q : ℕ) (query : Message) := V19NativeGateCall.inputBank H.gates n q (lower H n d) query

theorem action (H : Hardware) (n d q : ℕ) (query : Message) (space : H.gates.fuel n ≤ q) :
    let E := ProverResponseLaw.insert (bank H n d q query)
    run (word H n d q) * E = E * run (selected H n d q query) := by
  dsimp only
  cases loaded : load H n d query with
  | none =>
    rw [V19NativeCallObservation.selected_rejected H n d q query loaded,run,Matrix.mul_one]
    exact V19NativeGateCall.native_rejected H n d q query loaded
  | some L =>
    obtain ⟨code,ok,h⟩ := V19NativeGateCall.native_accepted H n d q query space loaded
    have ran := (V19GateStreamPaddingOpening.load_some H n d query loaded).1
    simp only [V19NativeGateValidation.output,ran,Option.map_some,Option.getD_some] at ok
    simp only [selected,loaded,ok,Option.getD_some]
    exact h

theorem loaded_action (H : Hardware) (n d : ℕ) (query : Message) {L : Loaded d}
    (loaded : load H n d query = some L) (s : ℕ) :
    let q := L.block.qubits+s
    let E := ProverResponseLaw.insert (bank H n d q query)
    run (word H n d q) * E = E * run (selected H n d q query) := by
  dsimp only
  obtain ⟨ran,ok⟩ := V19GateStreamPaddingOpening.load_some H n d query loaded
  have valid : V19GateStream.decode (V19GateResultStream.emitted (H.gates.run n query)) = some L.block := by
    simpa only [ran,V19GateResultStream.emitted,Option.map_some,Option.getD_some] using ok
  have enough : lower H n d ≤ L.block.qubits := by
    simpa only [lower,V19NativeGateValidation.minimum,ite_eq_left L.dim] using L.fit
  rw [V19NativeCallObservation.selected_loaded H n d query loaded s]
  exact V19NativeGateCall.accepted H.gates n (lower H n d) query valid enough s

theorem measured (H : Hardware) (n d : ℕ) (query : Message) {L : Loaded d} (loaded : load H n d query = some L)
    (s : ℕ) (a : Fin (2^L.word.env)) :
    let q := L.block.qubits+s
    observedSlice (loaded_layout L) s (compress (bank H n d q query) (word H n d q)) a =
      V19CHVStartupWirePadding.extendMatrix
        ((V19MeasuredGateError.kraus d (2^L.word.env) L.word.columns a).submatrix (Fin.cast L.dim) (Fin.cast L.dim)) :=
  V19NativeCallObservation.slice H n d query loaded s _ _ (loaded_action H n d query loaded s) a

theorem reported (H : Hardware) (n d : ℕ) (query : Message) {L : Loaded d}
    (loaded : load H n d query = some L) (s ref : ℕ) (y : Option (Message × Message))
    (ρ : Operator (2^(Nat.clog 2 d+s)*ref)) :
    let q := L.block.qubits+s
    let measuredWord := compress (bank H n d q query) (word H n d q)
    let report := V19SharedOpening.report (V19SharedOpeningProgram.guarded H.observer) n (true::query) (q := L.word.env)
    (∑ a, if report a = y then
      let K := RewindCircuit.extend ref (observedSlice (loaded_layout L) s measuredWord a)
      K * ρ * Kᴴ else 0) =
    ∑ a, if report a = y then
      let K := RewindCircuit.extend ref (V19CHVStartupWirePadding.extendMatrix (s := s)
        ((V19MeasuredGateError.kraus d (2^L.word.env) L.word.columns a).submatrix (Fin.cast L.dim) (Fin.cast L.dim)))
      K * ρ * Kᴴ else 0 :=
  V19NativeCallObservation.reported_branch H n d query loaded s ref _ _ (loaded_action H n d query loaded s) y ρ

/-- The public clock controls both wires and the number of emitted primitive
gates. The memory dimension enters the validator only as a minimum width. -/
theorem resources (H : Hardware) (d q : ℕ → ℕ) (bound : Polynomial q) :
    Polynomial (fun n => width H n (d n) (q n)+(word H n (d n) (q n)).length) := by
  have fuel : Polynomial H.gates.fuel := ⟨H.gates.coefficient,H.gates.degree,fun _ => le_rfl⟩
  have capPoly : Polynomial (cap H.gates) := polyAdd fuel fuel
  have slots : Polynomial (capacity H.gates) := polyAdd capPoly (polyConst 1)
  let minWidth := fun n => lower H n (d n)
  have ctl := V19InputSizedController.resources H.gates
  have ctlQ : Polynomial (V19NativeGateCallLayout.controllerWidth H.gates) :=
    polyMono ctl (fun _ => Nat.le_add_right ..)
  have ctlG : Polynomial (fun n => (V19InputSizedController.word H.gates n).length) :=
    polyMono ctl (fun _ => Nat.le_add_left ..)
  have route : Polynomial (fun n => (V19GateResultStream.word (cap H.gates n)
      (V19NativeGateCallLayout.layout H.gates n (q n) (minWidth n))).length) :=
    polyMono (polyMul (polyConst 70) (polyMul (polyMul (polyConst 2) slots) slots)) (fun n =>
      V19GateResultStream.word_length (cap H.gates n) _)
  have gates := polyAdd (polyMul (polyConst 2) (polyAdd ctlG route)) (V19NativeGateBounds.dispatch minWidth slots bound)
  have budget := polyAdd (polyAdd ctlQ (V19NativeGateBounds.dispatchSpace minWidth slots bound)) gates
  simpa only [width,word,V19NativeGateCall.word_length] using budget

end
end OwfCommit.V19PhysicalGateCall
