import OwfCommit.Extraction.HonestSuffix.Coins
import OwfCommit.Recording.ResponseSampler.Loop
import OwfCommit.Extraction.CHV.WireOracle

/-! The controller appends each sampled row and its returned bit to a
single register. A failed pivot leaves every subsequent tick idle. -/
namespace OwfCommit.HonestSuffixLoop

open ClassicalInteraction InteractiveHashing
open MeasuredProgramPlan (Plan eval Bounded)
open ResponseSamplerLocal (bind constant map eval_bind eval_constant bounded_bind bounded_map)
open ResponseSamplerLoop (loop)
open HonestSuffixCoins (draw)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

abbrev Stage (Q : Type) (p k : ℕ) :=
  ℕ → Q → Message → Plan (Option (Bool × Q)) (2^p) k

abbrev State (Q : Type) := Option (Message × Q)

variable {Q : Type} {p k : ℕ} (B : Stage Q p k)

def emit {c : ℕ} (prior : Message) (x : Bits c) : Option (Bool × Q) → State Q :=
  Option.map (fun z => (prior ++ (List.ofFn x ++ [z.1]),z.2))

def act (c pos : ℕ) : State Q → Plan (State Q) (2^p) k
  | none => constant none
  | some (prior,q) =>
    bind (draw p k c) 1 fun x => map (B pos q (encodeRow pos x)) (emit prior x)

def tick (m w pos i : ℕ) : State Q → Plan (State Q) (2^p) k :=
  act B (w + (m-(i+1))) (pos+i)

abbrev run (m w pos : ℕ) (s : State Q) := loop s 3 (tick B m w pos) m

theorem bounded (m w pos : ℕ) (s : State Q) (cap : w+m ≤ k)
    (size : ∀ i q row, Bounded (B i q row) 2) :
    Bounded (run B m w pos s) (m*3) := by
  apply ResponseSamplerLoop.bounded
  intro i hi v
  rcases v with _ | ⟨prior,q⟩
  · exact ResponseSamplerLocal.bounded_constant _ _
  · have h : w + (m-(i+1)) ≤ k := by omega
    exact bounded_bind _ _ _ (HonestSuffixCoins.bounded p k _ h) fun x =>
      bounded_map _ _ _ (size _ _ _)

theorem first {α : Type} {d : ℕ} (s : α) (t : ℕ) (next : ℕ → α → Plan α d k)
    (m : ℕ) (E : α → Operator d) :
    eval (loop s t next (m+1)) ((m+1)*t) [] E =
      eval (next 0 s) t [] (fun u =>
        eval (loop u t (fun i => next (i+1)) m) (m*t) [] E) := by
  induction m generalizing E with
  | zero =>
    rw [loop,Nat.succ_mul,eval_bind]
    simp only [loop,eval_constant]
  | succ m ih =>
    rw [loop,Nat.succ_mul (m+1) t,eval_bind,ih]
    apply congrArg (eval (next 0 s) t [])
    funext u
    rw [loop,Nat.succ_mul,eval_bind]

theorem halted (m w pos : ℕ) (E : State Q → Operator (2^p)) :
    eval (run B m w pos none) (m*3) [] E = E none := by
  suffices h : ∀ j (E : State Q → Operator (2^p)),
      eval (loop none 3 (tick B m w pos) j) (j*3) [] E = E none from h m E
  intro j
  induction j with
  | zero => intro F; exact eval_constant _ _ _ _
  | succ j ih =>
    intro F
    rw [loop,Nat.succ_mul,eval_bind,ih]
    exact eval_constant _ _ _ _

theorem front (m w pos : ℕ) (s : State Q) (E : State Q → Operator (2^p)) :
    eval (run B (m+1) w pos s) ((m+1)*3) [] E =
      eval (act B (w+m) pos s) 3 []
        (fun u => eval (run B m w (pos+1) u) (m*3) [] E) := by
  have tail : (fun i => tick B (m+1) w pos (i+1)) = tick B m w (pos+1) := by
    funext i
    unfold tick
    rw [Nat.succ_sub_succ_eq_sub,show pos+(i+1) = pos+1+i by omega]
  unfold run
  rw [first,tail]
  simp only [tick,Nat.add_zero,Nat.zero_add,Nat.add_sub_cancel]

end
end OwfCommit.HonestSuffixLoop
