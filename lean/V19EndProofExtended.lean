import V19EndProofEndpoint
import V19FlowProofExtendCode
import V19RecordProofRoutines

/-! Closing on the persistent sender register while the extra private
registers are initialized in the canonical all-zero slot. -/
namespace OwfCommit.V19EndProofExtended
open V19FlowProofExtend (extend)
open ClassicalInteraction V19PublicKey V19IndexedWireHash
open V19UniformSender (Program width memory)
open V19KeyInjection (Tape)
open V19FairTapeMachine (WidthCode)
open V19EndProofInstance (Query Case valid script pos inputWord)
open V19EndProofModel (sender protocol)
open V19EndProofScript (run)
open V19ResponderProofLocal (constant)
open V19FlowProofPlan (Plan Bounded)
open V19ResponderProofLink (Final)
open V19ResponderProofData (Serves)
open V19FlowProofSpec (record)
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofJoin
open V19RoutineProofHistory (History)
open V19StackProofCode (Word)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (H : Program)

section
variable (n : ℕ) (i : Fin ((V19Grid.schedule I.wire f).copies.count n))
    (tape : Tape (V19Grid.schedule I.wire f) n) (a : Bits (F.width n))
    (entry : Option (Bits (F.width n))) (t : Transcript) (c : Message) (pol : Bool)
    (positive : 1 ≤ n)

def plan (blank : Fin (memory H n)) (j l k : ℕ) :=
  extend j l (V19EndProofEndpoint.plan hf C W H n i tape a entry t c pol positive blank k)

theorem bounded (blank : Fin (memory H n)) (j l : ℕ) {k : ℕ}
    (enough : V19EndProofEndpoint.cost hf C W H n i tape a entry t c pol positive ≤ k) :
    Bounded (plan hf C W H n i tape a entry t c pol positive blank j l k) 6 :=
  V19FlowProofExtend.bounded j l _
    (V19EndProofEndpoint.bounded hf C W H n i tape a entry t c pol positive blank enough)

theorem final (blank : Fin (memory H n)) (j l : ℕ) {k : ℕ} (small : 1 ≤ k) (size : width H n ≤ k) :
    Final (fun A B => A = V19RecordProofNative.slice
        (V19SlotProofValid.start (p := width H n) (d := memory H n) rfl j l) B)
      (plan hf C W H n i tape a entry t c pol positive blank j l k) 6
      (V19UniformCollisionReadout.terminalCode I f (sender I f H n) (V19Abort.rule I.wire f)
        n i (V19EndProofDilation.implementation (protocol I f) H n) pol positive blank
        tape a entry t c) := by
  intro test none
  have h := V19EndProofEndpoint.final hf C W H n i tape a entry t c pol positive blank small size
  refine (h test none).trans ?_
  unfold plan
  symm
  let e := V19SlotProofValid.start (p := width H n) (d := memory H n) rfl j l
  let P := V19EndProofEndpoint.plan hf C W H n i tape a entry t c pol positive blank k
  refine (V19FlowProofExtend.eval_extend j l P 6 (fun x => if test x then 1 else 0)).trans ?_
  apply congrArg (V19FlowProofPlan.eval P 6 [])
  funext x
  cases test x
  · rfl
  · change (1 : Operator (2^(width H n+j+2+(l+2)))).submatrix e e = 1
    ext a b : 1
    simp [Matrix.one_apply,e.injective.eq_iff]

end

variable {X : Type} {r n k : X → ℕ} {u : X → Word}
    (i : ∀ x, Fin ((V19Grid.schedule I.wire f).copies.count (n x)))
    (tape : ∀ x, Tape (V19Grid.schedule I.wire f) (n x))
    (a : ∀ x, Bits (F.width (n x))) (entry : ∀ x, Option (Bits (F.width (n x))))
    (t : X → Transcript) (c : X → Message) (pol : X → Bool) (positive : ∀ x, 1 ≤ n x)

theorem serves (blank : ∀ x, Fin (memory H (n x))) (j l : X → ℕ) (input : Fits r u)
    (N : Computes r u (digits n))
    (J : Computes r u (digits fun x => (i x).val))
    (Z : Computes r u (fun x => List.ofFn (tape x)))
    (V : Computes r u (fun x => List.ofFn (a x)))
    (E : Computes r u (fun x => record (entry x)))
    (T : History r u t) (U : Computes r u c) (O : Computes r u (fun x => [pol x]))
    (K : Computes r u (digits k)) (J' : Computes r u (digits j))
    (L' : Computes r u (digits l)) :
    Serves r u (fun x => plan hf C W H (n x) (i x) (tape x) (a x) (entry x)
      (t x) (c x) (pol x) (positive x) (blank x) (j x) (l x) (k x)) (fun _ => 6) (fun _ => record) :=
  V19FlowProofExtend.serves (V19SendProofUniform.sizes H input N).1 J' L'
    (V19EndProofEndpoint.serves hf C W H i tape a entry t c pol positive blank input N J Z V E T U O K)

end
end OwfCommit.V19EndProofExtended
