import OwfCommit.Circuits.Ancillas.Snapshot
import OwfCommit.Circuits.Ancillas.Uniform
import OwfCommit.Circuits.Ancillas.Native
import OwfCommit.Circuits.Transcript.QueryOnly

/-!
# Clocked gate programs as circuits with temporary qubits

The loader is run by a uniform classical routine on the request. A
successful load supplies one gate list and a measurement of its work
register. On any failed parse or timeout this construction prints the
empty gate list with an aborting reader.
-/
namespace OwfCommit.FreshAncilla

open SharedOpeningProgram (Hardware)
open AdaptiveVerifier (Input size input width dimension fits Active transport_equiv)
open CircuitDefer (Uniform Observer Queries)
open TranscriptCircuit (query_only query_tail)
open CircuitRoundSize (query_size query_qubits)
open CircuitModel (machine)
open WordAlgorithmCalc (Fits Computes identity)
open WordAlgorithmGrowth (self)
open CircuitContinuation (Equivalent)
open AdaptiveVerifierQuery (Query)
open WordAlgorithmJoin (digits)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
set_option maxRecDepth 2750

namespace Back

variable (M : Hardware) {c k : ℕ}

def block (x : Input c k) : Simple (width x) :=
  Simple.snapshot M (size x) (width x) (input x)

theorem uniform (c k : ℕ) :
    Uniform (size (c := c) (k := k)) input (fun x => (block M x).body) := by
  have F := fits c k
  have Z : Computes (size (c := c) (k := k)) input (fun x => x.val.encode ++ []) :=
    (identity _ _).output (fun _ => (List.append_nil _).symm)
  have Q := query_qubits F Z
  have N := query_size F Z (self _)
  exact Simple.uniform (C := block M) F Q
    (Simple.snapshot_space M F N Q (identity _ _))
    (Simple.snapshot_steps M F N Q (identity _ _))

abbrev Records (M : Hardware) (c k : ℕ) :=
  Queries (fun x : Input c k => (block M x).work + 0)

theorem observer (c k : ℕ) :
    Observer (size (c := c) (k := k)) input (fun x => (block M x).answer) := by
  let r := fun y : Records M c k => size y.1
  let src := fun y : Records M c k => input y.1 ++ List.ofFn y.2
  have F : Fits r src := obs_fit (fits c k) (uniform M c k)
  have Z : Computes r src (fun y => y.1.val.encode ++ List.ofFn y.2) := identity _ _
  exact Simple.snapshot_answer M F (query_size F Z (self r)) (query_qubits F Z)
    (query_only F Z) (h := fun y => y.2) (query_tail F Z)

def family (c k : ℕ) : Family where
  coefficient := c
  degree := k
  work x := (block M x).work
  records _ := 0
  program x := (block M x).body
  valid x := (block M x).valid
  output x := (block M x).answer
  generated := (generated_iff (fits c k)).mpr ⟨uniform M c k,observer M c k⟩

theorem correct (x : Input c k) :
    Equivalent ((family M c k).act x.val)
      ((machine M).act (size x) x.val.round.d (input x)) := by
  rw [(family M c k).active x]
  exact transport_equiv (dimension x) _ _ _ _
    (Simple.run_snapshot M (size x) (width x) (input x))

end Back
end
end OwfCommit.FreshAncilla
