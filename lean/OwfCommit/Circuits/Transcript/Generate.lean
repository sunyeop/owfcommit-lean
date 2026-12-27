import OwfCommit.Circuits.Transcript.Domain
import OwfCommit.Circuits.Transcript.Uniform
import OwfCommit.Circuits.Transcript.Calls

/-!
# A common instruction generator on widened verifier queries

The bound deciding whether to run the original controller depends on
the unmodified query and excludes its appended measurement history.
Disabling a call does not disable the transcript writer.
-/
namespace OwfCommit.TranscriptCircuit.Request

open CircuitDefer (Program Uniform Valid Queries Observer)
open AdaptiveVerifier (Family Active active_iff)
open CircuitRoundSize (query_size query_qubits)
open WordAlgorithmCalc (Fits Computes identity)
open WordAlgorithmGrowth (Poly self)
open WordAlgorithmPredicate (Checks transfer natLt branch)
open WordAlgorithmJoin (digits number)
open WordAlgorithmRelease (literal)
open TranscriptBridge.Terminal (Writer)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 740000
set_option maxRecDepth 2300

variable {c k : ℕ} (A : Family)

def enabled (x : Request c k) := Active A.coefficient A.degree x.q

instance (x : Request c k) : Decidable (enabled A x) := by
  unfold enabled
  infer_instance

theorem check {X : Type} {r : X → ℕ} {u tail : X → Message}
    (j : X → Request c k) (F : Fits r u)
    (Z : Computes r u (fun i => (j i).q.encode ++ tail i))
    (h : Poly r (fun i => (j i).size)) : Checks r u (fun i => enabled A (j i)) := by
  have old := query_size F Z (h.mono (fun i => (j i).original_le))
  have cap := capacity_computes A.coefficient A.degree F old
  apply transfer (WordAlgorithmPredicate.not F (natLt F cap (query_length F Z)))
  intro i
  rw [enabled,active_iff,not_lt]
  exact ⟨fun le => ⟨le,(j i).dimension⟩,fun p => p.1⟩

abbrev observations (x : Request c k) := (call A x.q).records
def commands (x : Request c k) := (call A x.q).body
def respond (x : Request c k) := (call A x.q).answer

theorem controller (c k : ℕ) :
    Uniform (size (c := c) (k := k)) bytes (commands A) := by
  have F := fits c k
  have z := restored c k
  have test := check A id F z (self _)
  apply branch_uniform F test
  · let p := fun y : {x : Request c k // enabled A x} => y.val
    let a : {x : Request c k // enabled A x} → A.toSource.Domain :=
      fun y => ⟨y.val.q,y.property⟩
    have g := compose_uniform a (Poly.restrict F p)
      (AdaptiveVerifier.fits A.coefficient A.degree)
      A.ready.1 ((query_only F z).restrict p)
      ((self _).mono (fun y => y.val.original_le))
    apply uniform_of_encode (Poly.restrict F p) g
    intro y
    unfold commands
    rw [call_on A y.val.q y.property]
  · let p := fun y : {x : Request c k // ¬ enabled A x} => y.val
    have f := Poly.restrict F p
    have g := nil_uniform f ((query_qubits F z).restrict p) (number f 0)
    apply uniform_of_encode f g
    intro y
    unfold commands
    rw [call_off A y.val.q y.property]
    rfl

def logged (W : Writer) (x : Request c k) : Program (Nat.clog 2 x.q.round.d + x.bits)
    (observations A x) :=
  log x.bits (commands A x) (terminalMask W x.room x.q)

theorem valid (W : Writer) (x : Request c k) : Valid (logged A W x) :=
  log_valid _ _ _ (call A x.q).ok

theorem uniform (W : Writer) (c k : ℕ) :
    Uniform (size (c := c) (k := k)) bytes (logged A W) :=
  log_uniform (X := Request c k) (q := fun x => Nat.clog 2 x.q.round.d)
    (s := observations A) (A := commands A) (b := bits) (mask := fun x => terminalMask W x.room x.q)
    (fits c k) (controller A c k) (widths c k) (masks W c k)

abbrev Outcomes (A : Family) (c k : ℕ) :=
  Queries (observations (c := c) (k := k) A)

theorem observer (c k : ℕ) :
    Observer (size (c := c) (k := k)) bytes (respond A) := by
  let p := fun y : Outcomes A c k => y.1
  let src := fun y : Outcomes A c k => y.1.bytes ++ List.ofFn y.2
  let r := fun y : Outcomes A c k => y.1.size
  have F : Fits r src :=
    CircuitFeedforward.query_fit (fits c k) (controller A c k)
  have Z := original p (tail := fun y => List.ofFn y.2) F (identity r src) (self r)
  have test := check A p F Z (self r)
  apply branch F test
  · let J := {y : Outcomes A c k // enabled A y.1}
    let j : J → Outcomes A c k := Subtype.val
    let a : J → A.toSource.Domain := fun y => ⟨(j y).1.q,y.property⟩
    choose h inp out using fun y : J => call_answer_on A (j y).1.q y.property (j y).2
    let sel : J → Queries A.records := fun y => ⟨a y,h y⟩
    have pre := (Z.restrict j).output (w := fun y =>
      AdaptiveVerifier.input (sel y).1 ++ List.ofFn (sel y).2)
      (fun y => congrArg ((j y).1.q.encode ++ ·) (inp y))
    have rank : Poly (fun y => r (j y)) (fun y => AdaptiveVerifier.size (sel y).1) :=
      (self _).mono fun y => (j y).1.original_le
    exact (pre.seq ((A.ready.2.restrict sel).raise rank)).output (fun y => (out y).symm)
  · let j := fun y : {i : Outcomes A c k // ¬ enabled A i.1} => y.val
    exact (literal (Poly.restrict F j) []).output (fun y =>
      (call_answer_off A (j y).1.q y.property (j y).2).symm)

end
end OwfCommit.TranscriptCircuit.Request
