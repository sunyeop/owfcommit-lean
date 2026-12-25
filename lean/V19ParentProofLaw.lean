import V19ParentProofPlan

/-! Equality of pullbacks for the full report, including failure. -/
namespace OwfCommit.V19ParentProof

open ClassicalInteraction InteractiveHashing
open NativeTape.Reader (Jobs)
open V19UniformSender (memory interpreter)
open V19FlowProofPlan (eval)
open V19HonestProofPlan (SpecRow plan rows)
open V19ResponderProofLocal (eval_bind eval_constant eval_map)
open V19ResponderProofLoop (loop)
open V19ResponderProofEmbed (Realizes pull_constant)
open V19PropagateProof (pull pull_continueWith)
open V19JobProof (act exchange)
open V19HeavyParentInstrument (step maskSend jobs parentMask)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable (P : BitProtocol) (A : V19UniformSender.Program) (n k : ℕ) (rule : PublicStop.Rule)
local notation "C₀" => interpreter.circuit P A n

theorem front (j : ℕ) (a : SpecRow) (l : Schedule) (q : Cursor)
    (E : Cursor → Operator (memory A n)) :
    eval (walk A n k rule j (a::l) q) ((a::l).length*3) [] E =
      eval (act A n k rule j a.1 a.2 q) 3 [] fun u =>
        eval (walk A n k rule (j+2) l u) (l.length*3) [] E := by
  have shift : (fun i => row A n k rule j (a::l) (i+1)) = row A n k rule (j+2) l := by
    funext i
    unfold row
    rw [show j+2*(i+1) = j+2+2*i by omega]
    rfl
  unfold walk
  rw [List.length_cons,V19TailProofLoop.first,shift]
  rfl

variable (bound : A.gates.fuel n ≤ k)
include bound

theorem exchange_law (j : ℕ) (word : Message) (q : Cursor)
    (E : Cursor → Operator (memory A n)) :
    eval (exchange A n k rule j word q) 1 [] E =
      pull (step (C := C₀) rule n j word q) E := by
  rcases q with _ | ⟨t,c⟩
  · rw [exchange,eval_constant,step,pull_constant]
  · rw [exchange,eval_map,V19SendProofLaw.send_pull P A n k bound]
    have eq : V19JobProof.relay rule n t word =
        V19HeavyParentInstrument.route (C := C₀) rule n t word := by
      funext z
      rcases z with _ | ⟨_,_⟩ <;> rfl
    rw [eq]
    rfl

theorem rows_law (j m w pos : ℕ) (l : Schedule) (q : Cursor)
    (room : Ready (rows m w pos ++ l) k) (E : Cursor → Operator (memory A n)) :
    eval (walk A n k rule j (rows m w pos ++ l) q) ((rows m w pos ++ l).length*3) [] E =
      pull (V19HeavyParentInstrument.rows (C := C₀) rule n m w pos j q) fun u =>
        eval (walk A n k rule (j+2*m) l u) (l.length*3) [] E := by
  induction m generalizing pos j q with
  | zero =>
    rw [V19HeavyParentInstrument.rows,pull_constant,rows,List.nil_append,Nat.mul_zero,Nat.add_zero]
  | succ m ih =>
    rw [rows,List.cons_append] at room ⊢
    have cap : w+m ≤ k := (Nat.le_add_left _ pos).trans (room (pos,w+m) (by simp))
    have tail : Ready (rows m w (pos+1) ++ l) k := fun a h => room a (List.mem_cons_of_mem _ h)
    rw [front,act,show 3 = 1+(1+1) by rfl,eval_bind,V19TailProofCoins.law _ _ _ cap,
      V19HeavyParentInstrument.rows,pull_continueWith,V19TailProofCoins.native]
    apply Finset.sum_congr rfl
    intro x _
    apply congrArg (_ • ·)
    rw [eval_bind,exchange_law P A n k rule bound,pull_continueWith]
    apply congrArg (pull _)
    funext u
    rw [exchange_law P A n k rule bound,pull_continueWith]
    apply congrArg (pull _)
    funext v
    rw [ih (j+2) (pos+1) v tail,show j+2*(m+1) = j+2+2*m by omega]

theorem jobs_law (j : ℕ) (work : Jobs) (q : Cursor) (room : Ready (plan work) k)
    (E : Cursor → Operator (memory A n)) :
    eval (walk A n k rule j (plan work) q) ((plan work).length*3) [] E =
      pull (jobs (C := C₀) rule n work j q) E := by
  induction work generalizing j q with
  | nil =>
    rw [jobs,pull_constant]
    exact eval_constant _ _ _ _
  | cons a work ih =>
    obtain ⟨id,N⟩ := a
    have eq : plan ((id,N)::work) = rows N.challenges N.outputWidth 0 ++ plan work := rfl
    rw [eq] at room ⊢
    have tail : Ready (plan work) k := fun a h => room a (List.mem_append_right _ h)
    rw [rows_law P A n k rule bound _ _ _ _ _ _ room,jobs,pull_continueWith]
    apply congrArg (pull _)
    funext u
    exact ih _ u tail

theorem mask_law (z : ℕ) (q : Cursor) (E : Option Report → Operator (memory A n)) :
    eval (mask A n k z q) 1 [] E = pull (maskSend (C := C₀) z q) E := by
  rcases q with _ | ⟨t,c⟩
  · rw [mask,eval_constant,maskSend,pull_constant]
  · rw [mask,eval_map,V19SendProofLaw.send_pull P A n k bound]
    rfl

theorem execute_law (j z : ℕ) (work : Jobs) (q : Cursor) (room : Ready (plan work) k) :
    Realizes (Function.Embedding.refl (Fin (memory A n)))
      (execute A n k rule j z (plan work) q) ((plan work).length*3+1)
      (parentMask (C := C₀) rule n work j z q) := by
  intro E
  change eval _ _ [] E = pull _ E
  rw [execute,eval_bind,jobs_law P A n k rule bound _ _ _ room,parentMask,pull_continueWith]
  exact congrArg (pull _) (funext fun q => mask_law P A n k bound z q E)

end
end OwfCommit.V19ParentProof
