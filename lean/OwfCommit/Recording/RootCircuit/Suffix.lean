import OwfCommit.Recording.GuessCircuit.Prefix
import OwfCommit.Extraction.TerminalLift.SourceBase
import OwfCommit.Recording.TrialSubspace.Base

/-! The native sender suffix preserves arbitrary output observations,
including those made on the sender after the terminal measurement. -/
namespace OwfCommit.RootCircuitSuffix

open GuessCircuitPrefix (span step Place prefix_bound step_bound)
open RepairOperation (ipull Exact)
open TrialSubspace (Run)
open TrialDilation (Terminal before beforeSuffix route destination halt)
open ClassicalInteraction Matrix NativeSenderOpening
open MeasuredProgramPlan (Plan eval Bounded)
open ResponseSamplerLocal (constant bind eval_bind eval_constant eval_map bounded_constant bounded_bind bounded_map)
open SenderMachine (memory width interpreter)
open SenderCircuitPlan (send send_bounded)
open ContinuationTrial (BornRead)
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 2200
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable (P : BitProtocol) (A : SenderMachine.Program) (n k : ℕ) (live : Transcript → Bool)
    (tape : Bits (P.receiverCoins n))
local notation "sender" => interpreter.circuit P A n

variable (bound : A.gates.fuel n ≤ k)
variable {X : Type} [Fintype X] (abort : X)
local notation "Reader" => Terminal (C := sender) (P := P) (n := n) (X := X)

def value (T : Reader) (E : X → Operator (memory A n)) (a : Place) :=
  ipull (route (C := sender) (P := P) (n := n) abort T tape a) E

include bound in
theorem one (j : ℕ) (a : Place) (B : Reader) (x : X → Operator (memory A n)) :
    eval (step P A n k live tape j a) 1 [] (value P A n tape abort B x) =
      value P A n tape abort (before (C := sender) (P := P) (n := n) abort live B j) x a := by
  rcases a with _ | ⟨t,c⟩
  · rw [step,eval_constant]
    rfl
  · rw [step,eval_map,SenderCircuitLaw.send_pull P A n k bound]
    unfold value
    rw [route,before,RepairOperation.ipull_then]
    rfl

include bound in
theorem prefix_pull (offset : ℕ) (a : Place) (len : ℕ) (B : Reader) (x : X → Operator (memory A n)) :
    eval (span P A n k live tape offset a len) len [] (value P A n tape abort B x) =
      value P A n tape abort (beforeSuffix (C := sender) (P := P) (n := n) abort live offset len B) x a := by
  induction len generalizing B with
  | zero => rw [span,eval_constant,beforeSuffix]
  | succ len ih =>
    rw [span,eval_bind]
    simp_rw [one P A n k live tape bound]
    exact ih (before (C := sender) (P := P) (n := n) abort live B (offset+len))

variable {s : ℕ}
  (last : Transcript → Message → Run X (memory A n) k s)

def terminal : Place → Run X (memory A n) k s
  | none => ⟨constant abort,bounded_constant s abort⟩
  | some (t,c) => last t c

theorem terminal_pull (B : Reader)
    (ok : ∀ t c, Exact (Function.Embedding.refl _) (last t c).plan s (B tape t c))
    (a : Place) (E : X → Operator (memory A n)) :
    eval (terminal A n k abort last a).plan s [] E = value P A n tape abort B E a := by
  rcases a with _ | ⟨t,c⟩
  · simp only [terminal,eval_constant,value,route,TerminalLiftSource.halt_pull]
  · exact ok t c E

def suffix (offset len : ℕ) (a : Place) (fit : A.gates.fuel n ≤ k) :
    Run X (memory A n) k (len+s) :=
  ⟨bind (span P A n k live tape offset a len) len (fun b => (terminal A n k abort last b).plan),
   bounded_bind _ _ _ (prefix_bound P A n k live tape fit offset a len)
      (fun b => (terminal A n k abort last b).bound)⟩

theorem suffix_exact (offset len : ℕ) (a : Place) (B : Reader)
    (ok : ∀ t c, Exact (Function.Embedding.refl _) (last t c).plan s (B tape t c)) :
    Exact (Function.Embedding.refl _)
      (suffix P A n k live tape abort last offset len a bound).plan (len+s)
      (route (C := sender) (P := P) (n := n) abort
        (beforeSuffix (C := sender) (P := P) (n := n) abort live offset len B) tape a) := by
  intro E
  simp only [suffix,eval_bind,terminal_pull P A n k tape abort last B ok,
    prefix_pull P A n k live tape bound]
  rfl

end
end OwfCommit.RootCircuitSuffix
