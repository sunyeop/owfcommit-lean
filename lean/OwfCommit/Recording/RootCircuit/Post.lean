import OwfCommit.Recording.RootCircuit.Suffix
import OwfCommit.Recording.HeavySources.FreshTrial
import OwfCommit.Binding.PrivateRootTrial

/-! A fixed receiver tape drives the actual first post-mask reply, the
measured exchange and the remaining transcript until the terminal row. -/
namespace OwfCommit.RootCircuitPost
open RootCircuitSuffix (value one suffix suffix_exact)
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

variable {s : ℕ}

include bound in
theorem head_exact (j : ℕ) (a : Place) (B : Reader)
    (Q : Place → Run X (memory A n) k s)
    (ok : ∀ b, Exact (Function.Embedding.refl _) (Q b).plan s
      (route (C := sender) (P := P) (n := n) abort B tape b)) :
    Exact (Function.Embedding.refl _)
      (bind (step P A n k live tape j a) 1 (fun b => (Q b).plan)) (1+s)
      (route (C := sender) (P := P) (n := n) abort
        (before (C := sender) (P := P) (n := n) abort live B j) tape a) := by
  intro E
  have h (b : Place) : eval (Q b).plan s [] E = value P A n tape abort B E b := ok b E
  rw [eval_bind]
  simp_rw [h]
  exact one P A n k live tape bound abort j a B E

variable (last : Transcript → Message → Run X (memory A n) k s)

def after (j off len : ℕ) (a : Place) (fit : A.gates.fuel n ≤ k) :
    Run X (memory A n) k (1+(len+s)) :=
  let Q b := suffix P A n k live tape abort last off len b fit
  ⟨bind (step P A n k live tape j a) 1 (fun b => (Q b).plan),
    bounded_bind _ _ _ (step_bound P A n k live tape fit j a) (fun b => (Q b).bound)⟩

theorem after_exact (j off len : ℕ) (a : Place) (B : Reader)
    (ok : ∀ t c, Exact (Function.Embedding.refl _) (last t c).plan s (B tape t c)) :
    Exact (Function.Embedding.refl _)
      (after P A n k live tape abort last j off len a bound).plan (1+(len+s))
      (route (C := sender) (P := P) (n := n) abort
        (before (C := sender) (P := P) (n := n) abort live
          (beforeSuffix (C := sender) (P := P) (n := n) abort live off len B) j)
        tape a) :=
  head_exact P A n k live tape bound abort j a _
    (fun b => suffix P A n k live tape abort last off len b bound)
    (fun b => suffix_exact P A n k live tape bound abort last off len b B ok)

end
end OwfCommit.RootCircuitPost
