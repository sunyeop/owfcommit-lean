import OwfCommit.Extraction.JobIntervals.Basic
import OwfCommit.Recording.Construction.Draw

/-! Each row uses the actual sender twice. Both maps retain all surviving
coordinates and carry zero tests on failure through the remaining jobs. -/
namespace OwfCommit.SourceJob

open ClassicalInteraction InteractiveHashing NativeSenderOpening
open NativeTape.Reader (Jobs)
open SenderMachine (memory width)
open MeasuredProgramPlan (eval)
open ResponseSamplerLocal (eval_bind eval_constant)
open ResponseSamplerLoop (loop)
open ResponseSamplerEmbed (pull_constant)
open ResponseSamplerLink (Relation Live)
open EffectBound (pull pull_continueWith)
open HeavyParentInstrument (Program Route step jobs)
open RecorderConstructionDraw (Mixtures)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable (A : SenderMachine.Program) (n k : ℕ) (rule : PublicStop.Rule)

theorem rows_front (j m w pos : ℕ) (q : State) (F : State → Operator (memory A n)) :
    eval (rows A n k rule j (m+1) w pos q) ((m+1)*3) [] F =
      eval (act A n k rule j pos (w+m) q) 3 [] fun u =>
        eval (rows A n k rule (j+2) m w (pos+1) u) (m*3) [] F := by
  have shift : (fun i => tick A n k rule j (m+1) w pos (i+1)) =
      tick A n k rule (j+2) m w (pos+1) := by
    funext i
    unfold tick
    rw [Nat.succ_sub_succ_eq_sub,show pos+(i+1) = pos+1+i by omega,
      show j+2*(i+1) = j+2+2*i by omega]
  unfold rows
  rw [HonestSuffixLoop.first,shift]
  simp only [tick,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.add_sub_cancel]

theorem plan_front (j m w count : ℕ) (q : State) (F : State → Operator (memory A n)) :
    eval (plan A n k rule j m w (count+1) q) ((count+1)*(m*3)) [] F =
      eval (rows A n k rule j m w 0 q) (m*3) [] fun u =>
        eval (plan A n k rule (j+2*m) m w count u) (count*(m*3)) [] F := by
  have shift : (fun i => block A n k rule j m w (i+1)) =
      block A n k rule (j+2*m) m w := by
    funext i
    unfold block
    rw [Nat.succ_mul,show j+(i*(2*m)+2*m) = j+2*m+i*(2*m) by omega]
  unfold plan
  rw [HonestSuffixLoop.first,shift]
  simp only [block,Nat.zero_mul,Nat.add_zero]

variable {C : Circuit} {R : Relation C.memory (memory A n)}
    (f : C.Control → Message)

def liftPoint (p : Transcript × C.Control) : HonestSuffixCode.Point := (p.1,f p.2)

structure Match (R : Relation C.memory (memory A n)) (f : C.Control → Message)
    (E : Route C → Operator C.memory) (F : State → Operator (memory A n)) : Prop where
  left : E none = 0
  right : F none = 0
  some : ∀ p, R (E (.some p)) (F (.some (liftPoint (C := C) f p)))

variable (zero : R 0 0)
    (send : ∀ j t c, Live R R (fun z => (z.1,f z.2))
      (SenderCircuitPlan.send A n k j t (f c)) 1 (Program.send (C.send j t c)))
    (mix : Mixtures R)

include zero send in
theorem exchange_live (j : ℕ) (word : Message) (p : Transcript × C.Control) :
    Live R R (liftPoint (C := C) f)
      (exchange A n k rule j word (some (liftPoint (C := C) f p))) 1
      (step (C := C) rule n j word (some p)) := by
  obtain ⟨t,c⟩ := p
  apply (send j t c).change zero (HeavyParentInstrument.route (C := C) rule n t word)
    (relay rule n t word) rfl rfl
  rintro ⟨m,u⟩
  simp only [relay,HeavyParentInstrument.route]
  split <;> split <;> rfl

include zero send in
theorem exchange_match (j : ℕ) (word : Message) {E F} (H : Match A n (C := C) R f E F) :
    Match A n (C := C) R f
      (fun q => pull (step rule n j word q) E)
      (fun q => eval (exchange A n k rule j word q) 1 [] F) where
  left := (pull_constant _ E).trans H.left
  right := (eval_constant _ _ _ _).trans H.right
  some p := exchange_live A n k rule (C := C) f zero send j word p E F H.left H.right H.some

include zero send mix in
theorem rows_match (j m w pos : ℕ) (cap : w+m ≤ k)
    {E F} (H : Match A n (C := C) R f E F) :
    Match A n (C := C) R f
      (fun q => pull (HeavyParentInstrument.rows rule n m w pos j q) E)
      (fun q => eval (rows A n k rule j m w pos q) (m*3) [] F) := by
  induction m generalizing j pos with
  | zero =>
    simp only [HeavyParentInstrument.rows,pull_constant,rows,loop,eval_constant]
    exact H
  | succ m ih =>
    have tail := ih (j+2) (pos+1) (by omega)
    have second := exchange_match A n k rule (C := C) f zero send (j+1) [] tail
    have first := fun row : Bits (w+m) =>
      exchange_match A n k rule (C := C) f zero send j (encodeRow pos row) second
    constructor
    · rw [HeavyParentInstrument.rows,pull_continueWith,HonestSuffixCoins.native]
      apply Finset.sum_eq_zero
      intro x _
      simp only [pull_continueWith]
      exact (congrArg (fun M => ((PMF.uniformOfFintype (Bits (w+m))) x).toReal • M)
        (first x).left).trans (smul_zero _)
    · rw [rows_front,act,show 3 = 1+(1+1) by rfl,eval_bind,
        HonestSuffixCoins.law _ _ _ (by omega)]
      apply Finset.sum_eq_zero
      intro x _
      rw [eval_bind]
      exact (congrArg (fun M => ((PMF.uniformOfFintype (Bits (w+m))) x).toReal • M)
        (first x).right).trans (smul_zero _)
    · intro p
      rw [HeavyParentInstrument.rows,pull_continueWith,HonestSuffixCoins.native,
        rows_front,act,show 3 = 1+(1+1) by rfl,eval_bind,
        HonestSuffixCoins.law _ _ _ (by omega)]
      apply mix
      intro x
      simp only [pull_continueWith,eval_bind]
      exact (first x).some p

def Sized (work : Jobs) (m w : ℕ) : Prop :=
  ∀ a ∈ work, a.2.challenges = m ∧ a.2.outputWidth = w

include zero send mix in
theorem jobs_match (j m w : ℕ) (work : Jobs) (size : Sized work m w)
    (cap : w+m ≤ k) {E F} (H : Match A n (C := C) R f E F) :
    Match A n (C := C) R f
      (fun q => pull (jobs rule n work j q) E)
      (fun q => eval (plan A n k rule j m w work.length q) (work.length*(m*3)) [] F) := by
  induction work generalizing j with
  | nil =>
    simp only [jobs,pull_constant,plan,List.length_nil,loop,eval_constant]
    exact H
  | cons a work ih =>
    obtain ⟨id,N⟩ := a
    obtain ⟨hm,hw⟩ := size (id,N) (by simp)
    change N.challenges = m at hm
    change N.outputWidth = w at hw
    have tail := ih (j+2*m) (fun x h => size x (List.mem_cons_of_mem _ h))
    simp only [jobs,pull_continueWith,NativeHonestTree.NodeSpec.rounds,hm,hw,
      List.length_cons,plan_front]
    exact rows_match A n k rule (C := C) f zero send mix j m w 0 cap tail

include zero send mix in
theorem live (j m w : ℕ) (work : Jobs) (size : Sized work m w) (q : Route C)
    (cap : w+m ≤ k) :
    Live R R (liftPoint (C := C) f)
      (plan A n k rule j m w work.length (q.map (liftPoint (C := C) f))) (work.length*(m*3))
      (jobs (C := C) rule n work j q) := by
  intro E F e g h
  have H := jobs_match A n k rule (C := C) f zero send mix j m w work size cap
    (E := E) (F := F) ⟨e,g,h⟩
  rcases q with _ | p
  · have e₀ := H.left
    have g₀ := H.right
    simp only [Option.map_none,e₀,g₀]
    exact zero
  · exact H.some p

end
end OwfCommit.SourceJob
