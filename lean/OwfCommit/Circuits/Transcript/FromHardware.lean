import OwfCommit.Circuits.Transcript.Install
import OwfCommit.Circuits.Ancillas.Correspondence
import OwfCommit.Circuits.Ancillas.UniformLog
import OwfCommit.Circuits.Ancillas.Attach

/-!
# Widening a general verifier with temporary quantum memory

First compile the bounded port of its generated device to a clocked
classical controller. Recover the old packet before invoking that
controller. An exchange of work wires implements one invocation while
preserving every previously written slot. Reading the temporary suffix
and the reference semantics use the same basis order as the original.
-/
namespace OwfCommit.TranscriptCircuit.Request

open FrontierCircuit (Device)
open CircuitModel (machine)
open SharedOpeningProgram (Hardware)
open FreshAncilla (Simple Generated generated_iff obs_fit)
open CircuitDefer (Uniform Observer Queries)
open CircuitRoundSize (query_size query_qubits)
open CircuitOracle (addBits)
open WordAlgorithmGrowth (self)
open WordAlgorithmCalc (Fits Computes identity)
open TranscriptBridge.Terminal (Writer)
open GuessCircuitCost (Round)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 2800

variable {c k : ℕ} (M : Hardware)

def raw (x : Request c k) : Simple (Nat.clog 2 x.q.round.d) :=
  Simple.snapshot M x.q.round.size (Nat.clog 2 x.q.round.d) x.q.encode

theorem raw_uniform (c k : ℕ) :
    Uniform (size (c := c) (k := k)) bytes (fun x => (raw M x).body) := by
  have F := fits c k
  have Z := restored c k
  have Q := query_qubits F Z
  have N := query_size F Z ((self _).mono fun x => x.original_le)
  exact Simple.uniform (C := raw M) F Q
    (Simple.snapshot_space M F N Q (query_only F Z))
    (Simple.snapshot_steps M F N Q (query_only F Z))

abbrev RawResults (M : Hardware) (c k : ℕ) :=
  Queries (fun x : Request c k => (raw M x).work + 0)

theorem raw_observer (c k : ℕ) :
    Observer (size (c := c) (k := k)) bytes (fun x => (raw M x).answer) := by
  let j := fun y : RawResults M c k => y.1
  let r := fun y : RawResults M c k => y.1.size
  let u := fun y : RawResults M c k => y.1.bytes ++ List.ofFn y.2
  have F : Fits r u := obs_fit (fits c k) (raw_uniform M c k)
  have Z := original j (tail := fun y => List.ofFn y.2) F (identity r u) (self r)
  have N := query_size F Z ((self r).mono fun y => y.1.original_le)
  exact Simple.snapshot_answer M F N (query_qubits F Z) (query_only F Z)
    (h := fun y => y.2) (query_tail F Z)

theorem raw_generated (c k : ℕ) :
    Generated (size (c := c) (k := k)) bytes (q := fun x => Nat.clog 2 x.q.round.d)
      (w := fun x => (raw M x).work) (s := fun _ => 0)
      (fun x => (raw M x).body) (fun x => (raw M x).answer) :=
  (generated_iff (fits c k)).mpr ⟨raw_uniform M c k,raw_observer M c k⟩

theorem widen (W : Writer) (room : ∀ n, M.gates.fuel n ≤ capacity c k n) :
    ∃ E : Device, ∀ x : Request c k,
      Attaches ((machine M).act x.q.round.size x.q.round.d x.q.encode)
        (E.denote.act x.size (x.q.round.d * 2^x.bits) x.bytes)
        (addBits (terminalMask W x.room x.q)) := by
  have F := fits c k
  have L (x : Request c k) : (raw M x).work ≤ x.bits :=
    (Simple.snapshot_work_le M _ _ _).trans ((room _).trans x.room_le)
  obtain ⟨P,_,good⟩ := Simple.compile_logged (C := raw M)
    (mask := fun x => terminalMask W x.room x.q) F (query_qubits F (restored c k))
    (widths c k) (raw_generated M c k) L (masks W c k)
  refine ⟨device P,?_⟩
  intro x
  rw [device,Device.hardware]
  exact (raw M x).attaches_calls x.bits (L x) (terminalMask W x.room x.q)
    x.dimension x.dim (Simple.run_snapshot M _ _ _) (good x).2

end
end OwfCommit.TranscriptCircuit.Request
