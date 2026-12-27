import OwfCommit.Protocol.HonestImplementation.Compute
import OwfCommit.Extraction.CHV.DiscreteCut

/-! Unary routines for the native source width and the public stopping
depth. The accuracy exponent is fixed. The cutoff may vary with the input. -/
namespace OwfCommit.SourceTag
open StackProgramCode StackProgramUnary
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmCompare WordAlgorithmTable WordAlgorithmBit
open WordAlgorithmSum (logTwo numEq)
open ThresholdParameters TreeSourceExtraction
set_option quotPrecheck false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n d t m b : X → ℕ} {u : X → Word}

theorem pivots_code (input : Fits r u) (N : Computes r u (digits n)) (D : Computes r u (digits d)) :
    Computes r u (digits fun x => pivots (n x) (d x)) :=
  minus input (times input (number input 7) (maximum input N D))
    (HonestImplementationCompute.out input N (number input 0))

theorem label_width (input : Fits r u) (N : Computes r u (digits n)) (D : Computes r u (digits d)) :
    Computes r u (digits fun x => labelWidth (n x) (d x)) :=
  plus input (HonestImplementationCompute.out input N (number input 0)) (pivots_code input N D)

theorem tag_width (input : Fits r u) (N : Computes r u (digits n)) (T : Computes r u (digits t)) :
    Computes r u (digits fun x => t x - min (t x) (deficit (n x))) := by
  have A := plus input (times input (number input 2) (logTwo input N)) (number input 4)
  apply numEq (minus input T A)
  intro x
  unfold deficit depth
  omega

theorem seed_width (input : Fits r u) (N : Computes r u (digits n)) (D : Computes r u (digits d))
    (T : Computes r u (digits t)) :
    Computes r u (digits fun x => labelWidth (n x) (d x) - (t x - min (t x) (deficit (n x)))) :=
  minus input (label_width input N D) (tag_width input N T)

theorem constant_power (a : ℕ) (input : Fits r u) (N : Computes r u (digits n)) :
    Computes r u (digits fun x => n x ^ a) := by
  induction a with
  | zero => simpa only [pow_zero] using number input 1
  | succ a ih => exact numEq (times input ih N) (fun _ => (pow_succ ..).symm)

theorem depth_code (a : ℕ) (input : Fits r u) (M : Computes r u (digits m))
    (N : Computes r u (digits n)) (B : Computes r u (digits b)) :
    Computes r u (digits fun x => (CHVDiscreteCut.depth (m x) (n x) a (b x)).val) := by
  have E := constant_power a input (plus input N (number input 1))
  have L := logTwo input (times input (times input (number input 2) B) E)
  apply numEq (minus input M L)
  intro x
  simp only [CHVDiscreteCut.depth,CHVDiscreteCut.tail]
  omega

theorem stopping_depth (cfg : CHVDiscreteCut.Parameters) (a : ℕ)
    (input : Fits r u) (N : Computes r u (digits n)) (D : Computes r u (digits d)) :
    Computes r u (digits fun x =>
      (CHVDiscreteCut.depth (pivots (n x) (d x)) (n x) a cfg.cutoff).val) :=
  depth_code a input (pivots_code input N D) N (number input cfg.cutoff)

theorem stopped_width (input : Fits r u) (N : Computes r u (digits n)) (D : Computes r u (digits d))
    (T : Computes r u (digits t)) :
    Computes r u (digits fun x => output (n x) 0 + (pivots (n x) (d x) - t x)) :=
  plus input (HonestImplementationCompute.out input N (number input 0)) (minus input (pivots_code input N D) T)

end OwfCommit.SourceTag
