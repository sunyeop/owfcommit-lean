import OwfCommit.Recording.GuessCircuit.Prefix
import OwfCommit.Recording.GuessCircuit.Linear
import OwfCommit.Binding.SourceGuessEffect

/-! Carry the native source interval and post-mask report through the sender, retaining the exact fair score for every abort. -/
namespace OwfCommit.GuessCircuitMask

open ClassicalInteraction Matrix NativeSenderOpening
open MeasuredProgramPlan (Plan eval Bounded)
open ResponseSamplerLocal (constant bind eval_bind eval_constant eval_map bounded_constant bounded_bind bounded_map)
open SenderMachine (memory width interpreter)
open SenderCircuitPlan (send send_bounded)
open ContinuationTrial (BornRead)
open scoped Classical
noncomputable section
set_option maxHeartbeats 160000
set_option maxRecDepth 2200
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CompilerTarget TwoPhaseCommitment PublicHashKey
open GuessCircuitPrefix (Place span value)
open GuessCircuitPaths (yes effect)
open SourceGuessEffect (sourceClock maskClock maskRead sourceRead sourceEffect)
open private OwfCommit.ContinuationTrial.outcomeEffect from OwfCommit.Binding.ContinuationTrial
open private OwfCommit.SourceGuessEffect.rootEffect from OwfCommit.Binding.SourceGuessEffect

abbrev Mask := Option (Transcript × Message × Message)

variable {F : NativeTargetHash.Family} {d : ℕ → ℕ} (I : Index F) (f : FunctionFamily d)
    (A : SenderMachine.Program) (n k : ℕ) (R : PublicStop.Rule)
    (normal : (ProtocolGrid.schedule I.wire f).normal n = true)
    (i : Fin ((ProtocolGrid.schedule I.wire f).copies.count n)) (negate : Bool)
    (component : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1))

local notation "S₀" => ProtocolGrid.schedule I.wire f
local notation "P₀" => R.protocol (S₀).copies.protocol
local notation "C₀" => interpreter.circuit P₀ A n

def capture : Place → Plan Mask (memory A n) k
  | none => constant none
  | some (t,c) => ResponseSamplerLocal.map (send A n k (maskClock I f n i) t c)
      (Option.map (fun (m,z) => (t,m,z)))

def grade (x : Option Bool) : Mask → Operator (memory A n)
  | none => if x = none then 1 else 0
  | some (t,m,c) =>
      OwfCommit.SourceGuessEffect.rootEffect (C := C₀) I f n R normal i negate component t
        (some (m,c)) x

def len := maskClock I f n i - sourceClock I f n normal i

variable (tape : Bits ((R.protocol (ProtocolGrid.schedule I.wire f).copies.protocol).receiverCoins n))
    (t : Transcript) (c : Message)

def segment : Plan Place (memory A n) k :=
  span P₀ A n k (R.valid n) tape (sourceClock I f n normal i) (some (t,c)) (len I f n normal i)

def path : Plan Mask (memory A n) k :=
  bind (segment I f A n k R normal i tape t c) (len I f n normal i) (capture I f A n k i)

variable (bound : A.gates.fuel n ≤ k)

include bound in
theorem bounded : Bounded (path I f A n k R normal i tape t c) (len I f n normal i + 1) := by
  apply bounded_bind _ _ _ (GuessCircuitPrefix.prefix_bound P₀ A n k (R.valid n) tape bound _ _ _)
  rintro (_ | ⟨v,z⟩)
  · exact bounded_constant 1 none
  · exact bounded_map _ _ _ (send_bounded A n k bound _ _ _)

include bound in
theorem entry (a : Place) (x : Option Bool) :
    eval (capture I f A n k i a) 1 [] (grade I f A n R normal i negate component x) =
      value P₀ A n tape none (maskRead (C := C₀) I f n R normal i negate component) x a := by
  rcases a with _ | ⟨v,z⟩
  · rw [capture,eval_constant]
    cases x <;> simp [grade,value,OwfCommit.ContinuationTrial.outcomeEffect]
  · rw [capture,eval_map,SenderCircuitLaw.send_pull P₀ A n k bound]
    have same (y : Option (Message × Message)) :
        grade I f A n R normal i negate component x (y.map fun (m,c) => (v,m,c)) =
          OwfCommit.SourceGuessEffect.rootEffect (C := C₀) I f n R normal i negate component v y x := by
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
  rw [segment,GuessCircuitPrefix.effect P₀ A n k (R.valid n) tape bound]
  rfl

def result : Mask → Operator (memory A n)
  | none => (1/2:ℝ) • (1 : Operator (memory A n))
  | some (t,m,c) => GuessEffect.binaryEffect (C := C₀) I f n R negate normal component i t m c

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
    · simp only [E,result,grade,OwfCommit.SourceGuessEffect.rootEffect,ite_true,smul_zero,add_zero]
  rw [eq,GuessCircuitLinear.add,GuessCircuitLinear.scale]
  simp only [E,atom I f A n k R normal i negate component tape t c bound]
  rfl

end
end OwfCommit.GuessCircuitMask
