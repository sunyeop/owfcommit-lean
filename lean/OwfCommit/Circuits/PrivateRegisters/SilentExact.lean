import OwfCommit.Circuits.PrivateRegisters.SilentNative
import OwfCommit.Circuits.GateLists.NandCompiler

/-!
# The exact boundary for rejection by every verifier

At any fixed qubit width a finite device can accept every request,
execute an empty word and report an arbitrary fixed classical pair.
Both printers run in constant time without inspecting their input.
Thus the power-of-two test precisely separates dimensions where all
verifiers reject from dimensions where some verifier can answer.
-/
namespace OwfCommit.PrivateDimension

open FrontierCircuit (Device)
open TranscriptCircuit (Subject)
open CircuitModel (Interface Network machine)
open CircuitModel.Network (gates_output read_output)
open CircuitDefer (Program packet)
open AdaptiveVerifierQuery (Query)
open UniformWordMachine (Machine)
open StackProgramCompose (Outputs)
open StackProgramCode (Block Bank Runs out out_run)
open SharedOpeningProgram (Hardware)
open SharedOpening (decodeReport reportFrame decodeReport_frame)
open GateStream (encode decode_encode decode_size)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 2800

private def printWord : Message → Block ℕ
  | [] => StackProgramCode.idle ℕ
  | b :: bs => StackProgramCode.seq (out ℕ b) (printWord bs)

private theorem printWord_run (w : Message) (σ : Bank ℕ) :
    Runs (printWord w) σ σ w (w.length+1) := by
  induction w with
  | nil => exact StackProgramCode.idle_run σ
  | cons b w ih =>
    simpa only [printWord,List.cons_append,List.nil_append,List.length_cons,Nat.add_comm 1] using
      (out_run σ b).thenDo ih

private theorem fixed_printer (w : Message) :
    ∃ M : Machine, ∀ n z, Outputs M n z w := by
  obtain ⟨P,h⟩ := WordAlgorithmFinite.lower_nat (printWord w)
  let M : Machine := ⟨P,w.length+2,0⟩
  refine ⟨M,fun n z => ?_⟩
  obtain ⟨a,ran,eq⟩ := h (u := z) (printWord_run w _)
  refine ⟨a,?_,eq⟩
  simpa only [Machine.run,Machine.fuel,M,pow_zero,Nat.mul_one] using ran

/-- All requests at the fixed dimension succeed. Even the labels on
zero-probability measurement outcomes agree with the chosen report. -/
theorem constant_reply (p : ℕ) (m c : Message) :
    ∃ D : Device, ∀ n z, D.denote.load n (2^p) z ≠ none ∧
      ∀ i, (D.denote.act n (2^p) z).report i = some (m,c) := by
  let A : Program p 0 := []
  obtain ⟨G,gate⟩ := fixed_printer (encode (packet A))
  obtain ⟨O,read⟩ := fixed_printer (true :: reportFrame m c)
  let H : Hardware := ⟨G,O⟩
  refine ⟨Device.ofNetwork (Network.ofHardware H),fun n z => ?_⟩
  rw [Device.hardware]
  have loaded : (machine H).load n (2^p) z = some (CircuitDefer.port A) := by
    obtain ⟨em,len⟩ := gates_output (M := H) (gate n z)
    have bound : ∀ v, CircuitModel.emitted H n z = some v → v.length ≤ H.gates.fuel n := by
      intro v hv
      rw [em] at hv
      cases hv
      exact len
    rw [← CircuitModel.call_machine H n _ _ _ bound,em]
    exact CircuitDefer.call_packet A _ ((decode_size (decode_encode _)).trans len)
  refine ⟨by rw [loaded]; simp,?_⟩
  rw [Interface.act,Interface.select,loaded]
  intro i
  change decodeReport ((machine H).read n _) = some (m,c)
  rw [read_output (M := H) (read n _),decodeReport_frame]

theorem all_stop_iff (d : ℕ) :
    (∀ A : Subject, Stops A.target.denote d) ↔ 2^Nat.clog 2 d ≠ d := by
  refine ⟨?_,fun bad A => unsupported_dim A bad⟩
  intro all power
  obtain ⟨D,ok⟩ := constant_reply (Nat.clog 2 d) [true] []
  let q : Query := ⟨⟨0,3,fun _ => true,d,⟨0,Nat.le_max_left 1 _⟩⟩,
    fun _ => [],none,.challenge⟩
  have nope : D.denote.load q.round.size d q.encode = none := all (.device D) q rfl
  have yes := (ok q.round.size q.encode).1
  rw [power] at yes
  exact yes nope

theorem all_stop_padded_iff (x : Message) (d : ℕ) :
    (∀ A : Subject, Stops A.target.denote (d * StatementRegister.width x)) ↔
      2^Nat.clog 2 d ≠ d :=
  (all_stop_iff _).trans (not_congr (padded_power_iff x d))

/-- The same characterization holds query by query on the three
uncompiled interfaces. A genuine fixed report separates the enabled
device from the idle action. -/
theorem all_native_idle_iff (q : Query) :
    (∀ A : Subject, nativeAction A q = CircuitContinuation.idle q.round.d) ↔
      2^Nat.clog 2 q.round.d ≠ q.round.d := by
  refine ⟨?_,fun bad A => native_rejects A q bad⟩
  intro all power
  obtain ⟨D,can⟩ := constant_reply (Nat.clog 2 q.round.d) [true] []
  have yes := (can q.round.size q.encode).2
  have eq : D.denote.act q.round.size q.round.d q.encode = CircuitContinuation.idle q.round.d :=
    all (.device D)
  rw [power,eq] at yes
  have miss : (none : Option (Message × Message)) = some ([true],[]) :=
    yes ⟨0,Nat.zero_lt_one⟩
  contradiction

theorem all_native_padded_iff (x : Message) (d : ℕ) (q : Query)
    (eq : q.round.d = d * StatementRegister.width x) :
    (∀ A : Subject, nativeAction A q = CircuitContinuation.idle q.round.d) ↔
      2^Nat.clog 2 d ≠ d := by
  rw [all_native_idle_iff,eq]
  exact not_congr (padded_power_iff x d)

end
end OwfCommit.PrivateDimension
