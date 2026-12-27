import OwfCommit.Arguments.Initialization.Word

/-! Source and adaptive sends use the same gate word and the same observer
as the native graph program, including the abort-on-timeout convention. -/
namespace OwfCommit.ProverInitializationChannel

open ClassicalInteraction ProverInstruments HamiltonianProtocol GraphInteraction
open ArgumentReduction RelationExecution
open ProverInitializationScript (History Script readout probe)
open SharedOpeningProgram (Hardware Query Program adaptivePhysical adaptive guarded sourcePhysical
  uniformFamily uniformGenerators uniformGenerator_polynomial)
open SenderMachine (memory width)
open SharedOpening (Word report observe decodeReport statementOutput)
open NPStreamRounds (bindLive relabel)
open ArgumentImplementationPad (Correct)
open GateStreamPaddingOpening (load adaptive_eq)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

open HeavyParentInstrument.Program (send)
open SharedOpeningProgram (adaptivePhysical_size sourcePhysical_size)
open private OwfCommit.SharedOpeningProgram.fromBlock from OwfCommit.Model.SharedOpeningProgram

variable (H : Hardware) (n k : ℕ)

def channel (q : Query) : Script (memory H n) k (Option (Message × Message)) :=
  let op := adaptivePhysical H n (memory H n) q
  Script.call k op.1 (report (guarded H.observer) n op.2)

theorem blank (q : Query) : Correct (adaptivePhysical H n (memory H n) q).1 := by
  unfold adaptivePhysical
  rw [adaptive_eq]
  cases load H n (memory H n) q.encode with
  | none => exact fun _ => rfl
  | some s => exact s.word_blank

theorem valid (q : Query) (bound : H.gates.fuel n ≤ k) : (channel H n k q).Valid := by
  have le := (adaptivePhysical_size H n (memory H n) q).trans bound
  exact Script.valid_call _ _ (blank H n q) ((Nat.le_add_right _ _).trans le)
    ((Nat.le_add_left _ _).trans le)

theorem run (q : Query) (bound : H.gates.fuel n ≤ k) (ρ : State (memory H n)) :
    (channel H n k q).run 1 ρ =
      let op := adaptivePhysical H n (memory H n) q
      (send (op.1.send (guarded H.observer) n op.2)).run ρ := by
  have le := (adaptivePhysical_size H n (memory H n) q).trans bound
  exact Script.call_run _ _ ((Nat.le_add_right _ _).trans le) ρ

theorem stamp (q : Query) (h : History k) {m c : Message}
    (eq : (channel H n k q).value h = some (m,c)) :
    m.length ≤ (guarded H.observer).fuel n ∧ c.length ≤ (guarded H.observer).fuel n :=
  SharedOpening.report_length _ _ _ (readout (adaptivePhysical H n (memory H n) q).1.env h) eq

theorem source_blank : Correct (sourcePhysical H n).word := by
  rw [sourcePhysical,VerifierInputSource.rule,VerifierInputSource.create]
  cases GraphWire.readUnary (VerifierInputSource.init H n) with
  | none => exact fun _ => rfl
  | some pair =>
    obtain ⟨p,v⟩ := pair
    simp only [Option.bind_eq_bind,Option.bind_some]
    cases GateStream.decode v with
    | none => exact fun _ => rfl
    | some b =>
      simp only [Option.bind_some]
      by_cases fit : p ≤ b.qubits
      · rw [dite_eq_left fit]; exact fun _ => rfl
      · rw [dite_eq_right fit]; exact fun _ => rfl

def statement (i : Fin (2^(sourcePhysical H n).word.env)) :=
  statementOutput (guarded H.observer) n ((true::(Query.source n).encode) ++
    List.ofFn ((FiniteGateSet.basis (sourcePhysical H n).word.env).symm i))

def start : Script (memory H n) k (NPGenerator.Output ((guarded H.observer).fuel n)) :=
  Script.call k (sourcePhysical H n).word (statement H n)

theorem source_valid (bound : H.gates.fuel n ≤ k) : (start H n k).Valid := by
  have le := (sourcePhysical_size H n).trans bound
  have fit : (sourcePhysical H n).word.env ≤ k :=
    (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans le)
  exact Script.valid_call _ (statement H n) (source_blank H n) fit ((Nat.le_add_left _ _).trans le)

theorem source_run {R : Relation} (A : Program R) (bound : A.gates.fuel n ≤ k)
    (ρ : State (memory A.toHardware n)) :
    (start A.toHardware n k).run 1 ρ = (uniformGenerators A n).program.run ρ := by
  have le := (sourcePhysical_size A.toHardware n).trans bound
  have fit : (sourcePhysical A.toHardware n).word.env ≤ k :=
    (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans le)
  exact Script.call_run _ (statement A.toHardware n) fit ρ

end
end OwfCommit.ProverInitializationChannel
