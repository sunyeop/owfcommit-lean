import V19GuessProofPrefix
import V19GuessProofLinear
import V19SourceGuessEffect

/-! Carry the native source interval and post-mask report through the sender, retaining the exact fair score for every abort. -/
namespace OwfCommit.V19GuessProofMask

open ClassicalInteraction Matrix NativeSenderOpening
open V19FlowProofPlan (Plan eval Bounded)
open V19ResponderProofLocal (constant bind eval_bind eval_constant eval_map bounded_constant bounded_bind bounded_map)
open V19UniformSender (memory width interpreter)
open V19SendProofPlan (send send_bounded)
open V19NativeTrial (BornRead)
open scoped Classical
noncomputable section
set_option maxHeartbeats 160000
set_option maxRecDepth 2200
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CompilerTarget TwoPhaseCommitment V19PublicKey
open V19GuessProofPrefix (Place span value)
open V19GuessProofPaths (yes effect)
open V19SourceGuessEffect (sourceClock maskClock maskRead sourceRead sourceEffect)
open private OwfCommit.V19NativeTrial.outcomeEffect from V19NativeTrial
open private OwfCommit.V19SourceGuessEffect.rootEffect from V19SourceGuessEffect

abbrev Mask := Option (Transcript × Message × Message)

variable {F : NativeTargetHash.Family} {d : ℕ → ℕ} (I : Index F) (f : FunctionFamily d)
    (A : V19UniformSender.Program) (n k : ℕ) (R : PublicStop.Rule)
    (normal : (V19Grid.schedule I.wire f).normal n = true)
    (i : Fin ((V19Grid.schedule I.wire f).copies.count n)) (negate : Bool)
    (component : Fin ((V19Grid.schedule I.wire f).componentsPred n+1))

local notation "S₀" => V19Grid.schedule I.wire f
local notation "P₀" => R.protocol (S₀).copies.protocol
local notation "C₀" => interpreter.circuit P₀ A n

def capture : Place → Plan Mask (memory A n) k
  | none => constant none
  | some (t,c) => V19ResponderProofLocal.map (send A n k (maskClock I f n i) t c)
      (Option.map (fun (m,z) => (t,m,z)))

def grade (x : Option Bool) : Mask → Operator (memory A n)
  | none => if x = none then 1 else 0
  | some (t,m,c) =>
      OwfCommit.V19SourceGuessEffect.rootEffect (C := C₀) I f n R normal i negate component t
        (some (m,c)) x

def len := maskClock I f n i - sourceClock I f n normal i

variable (tape : Bits ((R.protocol (V19Grid.schedule I.wire f).copies.protocol).receiverCoins n))
    (t : Transcript) (c : Message)

def segment : Plan Place (memory A n) k :=
  span P₀ A n k (R.valid n) tape (sourceClock I f n normal i) (some (t,c)) (len I f n normal i)

def path : Plan Mask (memory A n) k :=
  bind (segment I f A n k R normal i tape t c) (len I f n normal i) (capture I f A n k i)

variable (bound : A.gates.fuel n ≤ k)

include bound in
theorem bounded : Bounded (path I f A n k R normal i tape t c) (len I f n normal i + 1) := by
  apply bounded_bind _ _ _ (V19GuessProofPrefix.prefix_bound P₀ A n k (R.valid n) tape bound _ _ _)
  rintro (_ | ⟨v,z⟩)
  · exact bounded_constant 1 none
  · exact bounded_map _ _ _ (send_bounded A n k bound _ _ _)

include bound in
theorem entry (a : Place) (x : Option Bool) :
    eval (capture I f A n k i a) 1 [] (grade I f A n R normal i negate component x) =
      value P₀ A n tape none (maskRead (C := C₀) I f n R normal i negate component) x a := by
  rcases a with _ | ⟨v,z⟩
  · rw [capture,eval_constant]
    cases x <;> simp [grade,value,OwfCommit.V19NativeTrial.outcomeEffect]
  · rw [capture,eval_map,V19SendProofLaw.send_pull P₀ A n k bound]
    have same (y : Option (Message × Message)) :
        grade I f A n R normal i negate component x (y.map fun (m,c) => (v,m,c)) =
          OwfCommit.V19SourceGuessEffect.rootEffect (C := C₀) I f n R normal i negate component v y x := by
      rcases y with _ | ⟨m,c⟩
      · cases x <;> rfl
      · rfl
    unfold Function.comp
    erw [funext same]
    rfl

include bound in
theorem atom (x : Option Bool) :
    eval (path I f A n k R normal i tape t c) (len I f n normal i + 1) []
      (grade I f A n R normal i negate component x) =
    (sourceRead (C := C₀) I f n R normal i negate component).effect tape t c x := by
  rw [path,eval_bind]
  simp_rw [entry I f A n k R normal i negate component tape bound]
  rw [segment,V19GuessProofPrefix.effect P₀ A n k (R.valid n) tape bound]
  rfl

def result : Mask → Operator (memory A n)
  | none => (1/2:ℝ) • (1 : Operator (memory A n))
  | some (t,m,c) => V19GuessEffect.binaryEffect (C := C₀) I f n R negate normal component i t m c

include bound in
theorem legal :
    eval (path I f A n k R normal i tape t c) (len I f n normal i + 1) []
      (result I f A n R normal i negate component) =
    sourceEffect (C := C₀) I f n R normal i negate component tape t c := by
  let E := grade I f A n R normal i negate component
  have eq : result I f A n R normal i negate component =
      fun v => E (some true) v + (1/2 : ℝ) • E none v := by
    funext v
    rcases v with _ | ⟨u,m,z⟩
    · simp [E,result,grade]
    · simp only [E,result,grade,OwfCommit.V19SourceGuessEffect.rootEffect,ite_true,smul_zero,add_zero]
  rw [eq,V19GuessProofLinear.add,V19GuessProofLinear.scale]
  simp only [E,atom I f A n k R normal i negate component tape t c bound]
  rfl

end
end OwfCommit.V19GuessProofMask
