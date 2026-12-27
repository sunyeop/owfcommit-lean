import OwfCommit.Arguments.Implementation.Install

/-! Separate the register chosen by the source from the gate table for the other calls. At the actual source this is the original physical sender. -/
namespace OwfCommit.ArgumentImplementationPhysical

open ClassicalInteraction NativeSenderOpening
open StackProgramCode (Word)
open NPRowCodec (encodeNat encodeTranscript)
open SharedOpeningProgram (Hardware adaptive adaptivePhysical guarded sourcePhysical SourceWord)
open SharedOpening (report observe decodeReport)
open SenderMachine (memory width initialized initializeSource)
open ArgumentImplementationFields ArgumentImplementationQuery
open OpeningLiveSend (graphQuery encode)
open WordAlgorithmTotal (output)
open ArgumentImplementationObserve (request native op answer)
open ArgumentImplementationDispatch (Outside)
open ArgumentImplementationInstall (Installed Call Readback)
open GateOpening (Read Send inputBlank)
open FiniteGateSet (gates)
open SenderMachine (Query)
open SharedOpeningProgram (guarded_false)
open ProverInstruments (State Action)
noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2200

open private OwfCommit.SharedOpeningProgram.noGate from OwfCommit.Model.SharedOpeningProgram
open private OwfCommit.SenderMachine.send_eq from OwfCommit.Model.SenderMachine

abbrev Slot (d : ℕ) := SharedOpening.Word d d × Word

def select (U : Hardware) (n d : ℕ) (q : Query) : Slot d :=
  match adaptive U n d q.encode with
  | some w => (w,true::q.encode)
  | none => (OwfCommit.SharedOpeningProgram.noGate _,[false])

def response (U : Hardware) (n : ℕ) {d : ℕ} (w : Slot d) (i : Fin (2^w.1.env)) :=
  (observe (guarded U.observer) n (w.2 ++ encodeNat i.val)).val

def action (U : Hardware) (n : ℕ) {d : ℕ} (w : Slot d) : Action Word d :=
  (⟨initialized w.1,fun i => decodeReport (response U n w i)⟩ : Send gates gates Word d).actual

def readout (U : Hardware) (n : ℕ) {d : ℕ} (w : Slot d) :=
  (⟨initialized w.1,fun i => (response U n w i).headD false⟩ : Read gates gates d).actual

def label (U : Hardware) (n : ℕ) (t : Transcript) (c : Word) (i : ℕ) :=
  (observe (guarded U.observer) n (true::((Query.label n t c).encode ++ encodeNat i))).val

private def build (U : Hardware) (n : ℕ) (S : SourceWord) (choose : Query → Slot (2^S.memoryBits)) : Circuit where
  memory := 2^S.memoryBits
  output := 2^S.memoryBits
  Control := Word
  control := []
  initial := InverterGateError.evolve (initializeSource S).prepare.actual inputBlank
  send j t c := action U n (choose (.send n j t c))
  prepare t c := (initialized (choose (.prepare n t c)).1).prepare.actual
  bit t c i := (label U n t c i.val).headD false
  witness t c i := (label U n t c i.val).drop 1
  distinguish t c := readout U n (choose (.read n t c))

def circuit (U : Hardware) (n : ℕ) (S : SourceWord) : Circuit :=
  build U n S (select U n (2^S.memoryBits))

theorem actual (P : BitProtocol) (U : Hardware) (n : ℕ) :
    SenderMachine.interpreter.circuit P U n = circuit U n (sourcePhysical U n) := by
  change (SenderMachine.describe P U n).actual = _
  have eq (q : Query) :
      SenderMachine.operation U n q = select U n (memory U n) q := by
    unfold SenderMachine.operation select
    cases adaptive U n (memory U n) q.encode <;> rfl
  exact congrArg (build U n (sourcePhysical U n)) (funext eq)

theorem record (U : Hardware) (n : ℕ) {d : ℕ} (w : Slot d) :
    action U n w = w.1.record (fun i => decodeReport (response U n w i)) := by
  let s : Send gates gates Word d := ⟨initialized w.1,fun i => decodeReport (response U n w i)⟩
  exact (OwfCommit.SenderMachine.send_eq s (SenderMachine.initialized_target w.1)).symm

/-- The empty word generated on a timeout is rejected by the same decoder. -/
theorem adaptive_congr {U B : Hardware} {n : ℕ} {v w : Word}
    (eq : output (U.gates.run n v) = output (B.gates.run n w)) (d : ℕ) :
    adaptive U n d v = adaptive B n d w := by
  unfold adaptive
  cases hu : U.gates.run n v with
  | none =>
    cases hb : B.gates.run n w with
    | none => rfl
    | some y =>
      rw [hu,hb] at eq
      change [] = y.output at eq
      simp only [Option.bind_eq_bind,Option.bind_some,← eq]
      rfl
  | some x =>
    cases hb : B.gates.run n w with
    | none =>
      rw [hu,hb] at eq
      change x.output = [] at eq
      simp only [Option.bind_eq_bind,Option.bind_some,eq]
      rfl
    | some y =>
      rw [hu,hb] at eq
      change x.output = y.output at eq
      simp only [Option.bind_eq_bind,Option.bind_some,eq]

theorem source_congr {U B : Hardware} {n : ℕ}
    (eq : output (U.gates.run n (Query.source n).encode) =
      output (B.gates.run n (Query.source n).encode)) :
    sourcePhysical U n = sourcePhysical B n := by
  unfold sourcePhysical
  rw [VerifierInputSource.rule,VerifierInputSource.rule]
  exact congrArg (fun v => (VerifierInputSource.create v).getD _) eq

theorem select_eq {U B : Hardware} {n : ℕ} {q : Query}
    (eq : output (U.gates.run n q.encode) = output (B.gates.run n q.encode)) (d : ℕ) :
    select U n d q = select B n d q := by
  rw [select,select,adaptive_congr eq]

theorem selected_env (U : Hardware) (n d : ℕ) (q : Query) :
    (select U n d q).1.env ≤ U.gates.fuel n := by
  unfold select
  cases e : adaptive U n d q.encode with
  | none => exact Nat.zero_le _
  | some w => exact (Nat.le_add_right _ _).trans (SharedOpeningProgram.adaptive_size _ _ _ _ e)

variable {H B U : Hardware} {L : ℕ → ℕ} {write : Call H L → Word}
  (I : ArgumentImplementationInstall.Tables H L B U write)

include I in
theorem response_eq {n d : ℕ} {q : Query} (other : Outside n q.encode)
    (fits : q.encode.length ≤ L n) (i : Fin (2^(select B n d q).1.env)) :
    response U n (select B n d q) i = response B n (select B n d q) i := by
  have addr := ArgumentImplementationInstall.label_length i
  have env := selected_env B n d q
  have size : (q.encode ++ encodeNat i.val).length ≤ ArgumentImplementationInstall.cap L B n := by
    rw [List.length_append,ArgumentImplementationInstall.cap]
    omega
  have ok := I.other n _ (other.extra (encodeNat i.val)) size
  unfold response
  have tag : (select B n d q).2 = true::q.encode ∨ (select B n d q).2 = [false] := by
    unfold select
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases tag with yes | no
  · rw [yes]
    exact ok
  · simp [no,guarded_false]

include I in
theorem action_eq {n d : ℕ} {q : Query} (other : Outside n q.encode) (fits : q.encode.length ≤ L n) :
    action U n (select U n d q) = action B n (select B n d q) := by
  rw [select_eq (q := q) (I.gate n _ other fits),record,record]
  exact congrArg ((select B n d q).1.record (C := Word)) (funext fun i =>
    congrArg decodeReport (response_eq I other fits i))

include I in
theorem readout_eq {n d : ℕ} {q : Query} (other : Outside n q.encode) (fits : q.encode.length ≤ L n) :
    readout U n (select U n d q) = readout B n (select B n d q) := by
  rw [select_eq (q := q) (I.gate n _ other fits),readout,readout]
  have eq := funext (response_eq (d := d) (q := q) I other fits)
  rw [eq]

end
end OwfCommit.ArgumentImplementationPhysical
