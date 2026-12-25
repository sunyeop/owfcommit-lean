import V19ResponderProofLink
import V19FlowProofLocal
import V19FlowProofSpec
import V19BridgeProofOutput
import V19DecodeProofLoad

/-! Six local measurements at the closing position. The first four calls
are independent of earlier measurement results. The share-sector bit
selects the fifth word. The sixth call copies the retained register. -/
namespace OwfCommit.V19EndProofScript
open V19FlowProofPlan
open V19ResponderProofLocal (bind)
open V19FlowProofLocal (action)
open V19ScheduleProofPlan (pad)
open V19SharedOpening (Word)
open V19DecodeProofWalk (Steps)
noncomputable section
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

abbrev Row (p : ℕ) := Word (2^p) (2^p)

def copy (p : ℕ) : Row p := (V19BridgeProofOutput.output ([] : Steps p)).word

structure Script (p v : ℕ) where
  prepare : Row p
  phase : Row p
  accepted : Row p
  sector : Row p
  reflect : Bool → Row p
  report : Bool → Bool → Bits p → Option (Bits v)

variable {p v k : ℕ}

def first {e : ℕ} (b : Bits e) := pad 1 b 0

def run (S : Script p v) (k : ℕ) : Plan (Option (Bits v)) (2^p) k :=
  V19ResponderProofLocal.bind (action k S.prepare (fun _ => ())) 1 fun _ =>
    V19ResponderProofLocal.bind (action k S.phase (fun _ => ())) 1 fun _ =>
      V19ResponderProofLocal.bind (action k S.accepted first) 1 fun a =>
        V19ResponderProofLocal.bind (action k S.sector first) 1 fun b =>
          V19ResponderProofLocal.bind (action k (S.reflect b) (fun _ => ())) 1 fun _ =>
            action k (copy p) (S.report a b)

open V19StackProofUnary V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofJoin
open V19DecodeProofList (Commands)

section
variable {X : Type} {p v : X → ℕ}

structure Static (r : X → ℕ) (u : X → V19StackProofCode.Word)
    (W : ∀ x, Row (p x)) : Prop where
  blank : ∀ x i, (W x).blank i = finProdFinEquiv (i,0)
  env : Computes r u (digits fun x => (W x).env)
  commands : Commands r u (fun x => V19DecodeProofLoad.instructions (W x))

structure Built (r : X → ℕ) (u : X → V19StackProofCode.Word)
    (S : ∀ x, Script (p x) (v x)) : Prop where
  width : Computes r u (digits p)
  prepare : Static r u (fun x => (S x).prepare)
  phase : Static r u (fun x => (S x).phase)
  accepted : Static r u (fun x => (S x).accepted)
  sector : Static r u (fun x => (S x).sector)
  reflect : ∀ b, Static r u (fun x => (S x).reflect b)
  report : ∀ {Y : Type} {s : Y → ℕ} {z : Y → V19StackProofCode.Word}
    (f : Y → X) (a b : Y → Bool) (out : ∀ i, Bits (p (f i))),
    Fits s z → Computes s z (digits fun i => r (f i)) → Computes s z (fun i => u (f i)) →
    Computes s z (fun i => [a i]) → Computes s z (fun i => [b i]) →
    Computes s z (fun i => List.ofFn (out i)) →
    Computes s z (fun i => V19FlowProofSpec.record ((S (f i)).report (a i) (b i) (out i)))

end
end
end OwfCommit.V19EndProofScript
