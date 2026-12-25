import V19MotionProofLoop
import V19ResponderProofLoop

/-! The counted program and the recursive controller share one history. -/
namespace OwfCommit.V19MotionProof

open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofJoin V19RoutineProofGrowth
open V19RoutineProofFlush V19RoutineProofRelease V19RoutineProofMul
open V19FlowProofPlan (Plan)
open V19ResponderProofData (Access Serves)
open V19ResponderProofCompose (thenDo fixed)

open V19ResponderProofLocal (constant bind)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false

open V19ResponderProofLoop (loop)
open private OwfCommit.V19MotionProof.discard_limit from V19MotionProofLoop

variable {d k : ℕ} {X Y : Type}

private theorem loop_eq {Y : Type} (m : ℕ) (f : ℕ → X → Plan X d k) (x : X) (n : ℕ)
    (Q : X → Plan Y d k) :
    view (bind (loop x m f n) (n*m) Q) =
      (V19BootProofScript.Script.loop m (fun i a => view (f i a)) x n).bind (n*m) (fun a => view (Q a)) := by
  induction n generalizing Y with
  | zero =>
    rw [loop,V19BootProofScript.Script.loop]
    simp [view,constant,V19ResponderProofLocal.bind,V19BootProofScript.Script.bind,V19BootProofScript.Script.replay]
  | succ n ih =>
    rw [loop,V19BootProofScript.Script.loop_step,OwfCommit.V19MotionProof.discard_limit]
    exact congrArg (fun z : V19BootProofScript.Script d k X =>
      z.bind ((n+1)*m) (fun a => view (Q a))) (ih (f n))

variable {padded estimates seeds T : ℕ} (P : Steps padded estimates seeds d k)

def Steps.atIndex (tape : Fin T → Fin padded) (i : ℕ) : Plan Bool d k :=
  if h : i < T then P.step (tape ⟨i,h⟩) else constant false

theorem Steps.counted (tape : Fin T → Fin padded) (j : Fin T) :
    P.run true T tape j = bind
      (loop true P.cost (fun i b => if b then P.atIndex tape i else constant false) j.val)
      (j.val*P.cost) P.atStop := by
  have inj : Function.Injective (view (X := Bool) (d := d) (k := k)) := by
    rintro ⟨_,_⟩ ⟨_,_⟩ eq
    simpa [view] using eq
  apply inj
  rw [Steps.as_loop,loop_eq]
  have eq : (fun i b => view (if b then P.atIndex tape i else constant false)) = P.visit tape := by
    funext i b
    cases b <;> by_cases good : i < T <;> simp [atIndex,visit,good]
  rw [eq]

end
end OwfCommit.V19MotionProof
