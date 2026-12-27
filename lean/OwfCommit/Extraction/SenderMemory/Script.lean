import OwfCommit.Recording.ResponseSampler.Link
import OwfCommit.Circuits.MeasuredPrograms.Local
import OwfCommit.Circuits.MeasuredPrograms.Spec
import OwfCommit.Arguments.Implementation.Output
import OwfCommit.Simulation.VerifierInput.Load

/-! Six local measurements at the closing position. The first four calls
are independent of earlier measurement results. The share-sector bit
selects the fifth word. The sixth call copies the retained register. -/
namespace OwfCommit.SenderMemoryScript
open MeasuredProgramPlan
open ResponseSamplerLocal (bind)
open MeasuredProgramLocal (action)
open RoundSchedulePlan (pad)
open SharedOpening (Word)
open VerifierInputWalk (Steps)
noncomputable section
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

abbrev Row (p : ℕ) := Word (2^p) (2^p)

def copy (p : ℕ) : Row p := (ArgumentImplementationOutput.output ([] : Steps p)).word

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
  ResponseSamplerLocal.bind (action k S.prepare (fun _ => ())) 1 fun _ =>
    ResponseSamplerLocal.bind (action k S.phase (fun _ => ())) 1 fun _ =>
      ResponseSamplerLocal.bind (action k S.accepted first) 1 fun a =>
        ResponseSamplerLocal.bind (action k S.sector first) 1 fun b =>
          ResponseSamplerLocal.bind (action k (S.reflect b) (fun _ => ())) 1 fun _ =>
            action k (copy p) (S.report a b)

open StackProgramUnary WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin
open VerifierInputList (Commands)

section
variable {X : Type} {p v : X → ℕ}

structure Static (r : X → ℕ) (u : X → StackProgramCode.Word)
    (W : ∀ x, Row (p x)) : Prop where
  blank : ∀ x i, (W x).blank i = finProdFinEquiv (i,0)
  env : Computes r u (digits fun x => (W x).env)
  commands : Commands r u (fun x => VerifierInputLoad.instructions (W x))

structure Built (r : X → ℕ) (u : X → StackProgramCode.Word)
    (S : ∀ x, Script (p x) (v x)) : Prop where
  width : Computes r u (digits p)
  prepare : Static r u (fun x => (S x).prepare)
  phase : Static r u (fun x => (S x).phase)
  accepted : Static r u (fun x => (S x).accepted)
  sector : Static r u (fun x => (S x).sector)
  reflect : ∀ b, Static r u (fun x => (S x).reflect b)
  report : ∀ {Y : Type} {s : Y → ℕ} {z : Y → StackProgramCode.Word}
    (f : Y → X) (a b : Y → Bool) (out : ∀ i, Bits (p (f i))),
    Fits s z → Computes s z (digits fun i => r (f i)) → Computes s z (fun i => u (f i)) →
    Computes s z (fun i => [a i]) → Computes s z (fun i => [b i]) →
    Computes s z (fun i => List.ofFn (out i)) →
    Computes s z (fun i => MeasuredProgramSpec.record ((S (f i)).report (a i) (b i) (out i)))

end
end
end OwfCommit.SenderMemoryScript
