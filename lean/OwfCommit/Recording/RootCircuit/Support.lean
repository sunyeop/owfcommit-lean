import OwfCommit.Recording.RootCircuit.Post
import OwfCommit.Recording.Construction.Support

/-! A fixed receiver tape drives the actual first post-mask reply, the
measured exchange and the remaining transcript until the terminal row. -/
namespace OwfCommit.RootCircuitSupport
open RootCircuitSuffix (terminal value one prefix_pull suffix)
open RootCircuitPost (after)
open RecorderConstructionSupport (eval_congr)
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


variable (last : Transcript → Message → Run X (memory A n) k s)

theorem supported (j off len : ℕ) (a : Place) (B : Reader)
    (ok : ∀ h : List (Bits k), h.length = 1 → ∀ m : List (Bits k), m.length = len →
      ∀ t c, (span P A n k live tape off ((step P A n k live tape j a).output h) len).output m =
        some (t,c) → Exact (Function.Embedding.refl _) (last t c).plan s (B tape t c)) :
    Exact (Function.Embedding.refl _)
      (after P A n k live tape abort last j off len a bound).plan (1+(len+s))
      (route (C := sender) (P := P) (n := n) abort
        (before (C := sender) (P := P) (n := n) abort live
          (beforeSuffix (C := sender) (P := P) (n := n) abort live off len B) j)
        tape a) := by
  intro E
  let J := beforeSuffix (C := sender) (P := P) (n := n) abort live off len B
  let U := step P A n k live tape j a
  let V b := span P A n k live tape off b len
  let R b := eval (terminal A n k abort last b).plan s [] E
  change eval (after P A n k live tape abort last j off len a bound).plan (1+(len+s)) [] E =
    value P A n tape abort
      (before (C := sender) (P := P) (n := n) abort live J j) E a
  simp only [after,suffix,eval_bind]
  rw [← one P A n k live tape bound abort]
  refine eval_congr U 1 ?_
  intro h h1
  change eval (V (U.output h)) len [] R = value P A n tape abort J E (U.output h)
  unfold J
  rw [← prefix_pull P A n k live tape bound abort]
  refine eval_congr (V (U.output h)) len ?_
  intro m hm
  cases eq : (V (U.output h)).output m with
  | none => simp only [R,terminal,eval_constant,value,route,TerminalLiftSource.halt_pull]
  | some pair =>
    obtain ⟨t,c⟩ := pair
    exact ok h h1 m hm t c eq E

end
end OwfCommit.RootCircuitSupport
