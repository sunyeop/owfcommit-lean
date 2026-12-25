import V19TagProofArithmetic
import V19HonestProofDigits
import V19HonestProofToeplitz

/-! Generate the actual public context sampled in challengeAt. The grid
component fixes the source threshold independently of the repetition.
The source value uses the protocol's precise zero padding. -/
namespace OwfCommit.V19TagProof
open V19StackProofCode V19StackProofUnary V19RoutineProofCalc V19RoutineProofGrowth
open V19RoutineProofJoin V19RoutineProofSub V19RoutineProofChoose V19RoutineProofBit
open V19RoutineProofSum (numEq)
open V19CircuitProofPacket (cat)
open V19HonestProofDigits (base source_code source_value)
open V19Parameters V19PublicKey V19CHVPrefixExecution
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 190000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2200
attribute [local irreducible] V19Grid.schedule

variable {X : Type} {r n : X → ℕ} {u : X → Word}

section
variable {e : X → ℕ}

theorem padded_value (input : Fits r u) (N : Computes r u (digits n))
    {y : ∀ x, Bits (e x)} (Y : Computes r u (fun x => List.ofFn (y x))) :
    Computes r u (fun x => List.ofFn (V19SourceHiding.paddedValue (n x) (e x) (y x))) := by
  have E := V19HonestProofBits.width input Y
  apply (cat input Y (uniformBits input (minus input (maximum input N E) E) false)).output
  intro x
  let l := List.ofFn (y x) ++ List.replicate (inputWidth (n x) (e x) - e x) false
  have eq : l.length = inputWidth (n x) (e x) := by simp [l,inputWidth]
  exact (List.ofFn_get l).symm.trans (List.ofFn_congr eq l.get)

end

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}

section One
variable {m : ℕ}

def cuts (ok : (V19Grid.schedule I.wire f).normal m = true)
    (i : Fin ((V19Grid.schedule I.wire f).componentsPred m+1))
    (l : Fin ((V19Grid.schedule I.wire f).repetitionsPred m+1)) : Fin 1 → Fin m := fun _ =>
  (V19Grid.thresholdAt I.wire f m ((V19Grid.normal_iff I.wire f m).mp ok)
    (((V19Grid.schedule I.wire f).copies.pair m)
      (((V19Grid.schedule I.wire f).copies.pair m).symm (i,l))).1).1

abbrev single (ok : (V19Grid.schedule I.wire f).normal m = true)
    (i : Fin ((V19Grid.schedule I.wire f).componentsPred m+1))
    (l : Fin ((V19Grid.schedule I.wire f).repetitionsPred m+1)) :=
  V19SourceExtraction.schedule (d := d m) (@cuts d F I f m ok i l) (PMF.pure (0 : Fin 1))

theorem threshold_eq (ok : (V19Grid.schedule I.wire f).normal m = true)
    (i : Fin ((V19Grid.schedule I.wire f).componentsPred m+1))
    (l : Fin ((V19Grid.schedule I.wire f).repetitionsPred m+1)) :
    V19SourceExtraction.threshold (@cuts d F I f m ok i l) (0 : Fin 1) =
      base m (V19Grid.rootPred F m+1) i.val+1 := by
  simp only [V19SourceExtraction.threshold,cuts,Equiv.apply_symm_apply,source_value]

end One

variable (normal : ∀ x, (V19Grid.schedule I.wire f).normal (n x) = true)
    (c : ∀ x, Fin ((V19Grid.schedule I.wire f).componentsPred (n x)+1))
    (j : ∀ x, Fin ((V19Grid.schedule I.wire f).repetitionsPred (n x)+1))

include normal c j

theorem threshold (K : V19IndexedWireHash.Code I) (input : Fits r u)
    (N : Computes r u (digits n)) (C : Computes r u (digits fun x => (c x).val)) :
    Computes r u (digits fun x => V19SourceExtraction.threshold
      (@cuts d F I f (n x) (normal x) (c x) (j x)) (0 : Fin 1)) := by
  have W := (V19HashProofEval.widths K input N).2.1
  have O := number input 1
  have M := plus input (minus input W O) O
  exact numEq (plus input (source_code input N M C) O)
    (fun x => (@threshold_eq d F I f (n x) (normal x) (c x) (j x)).symm)

theorem seed (K : V19IndexedWireHash.Code I) (input : Fits r u)
    (N : Computes r u (digits n)) (D : Computes r u (digits fun x => d (n x)))
    (C : Computes r u (digits fun x => (c x).val)) :
    Computes r u (digits fun x => (@single d F I f (n x) (normal x) (c x) (j x)).seedWidth
      (0 : Fin 1)) := by
  have H := seed_width input N D (threshold normal c j K input N C)
  exact numEq H (fun _ => rfl)

theorem label (K : V19IndexedWireHash.Code I) (input : Fits r u)
    (N : Computes r u (digits n)) (C : Computes r u (digits fun x => (c x).val))
    {y : ∀ x, Bits (d (n x))}
    {s : ∀ x, Bits ((@single d F I f (n x) (normal x) (c x) (j x)).seedWidth (0 : Fin 1))}
    (Y : Computes r u (fun x => List.ofFn (y x))) (G : Computes r u (fun x => List.ofFn (s x))) :
    Computes r u (fun x => List.ofFn ((@single d F I f (n x) (normal x) (c x) (j x)).label
      (0 : Fin 1) (s x) (y x))) := by
  have H := V19HonestProofToeplitz.matrix (seed := s)
    (y := fun x => V19SourceHiding.paddedValue (n x) (d (n x)) (y x)) input G
    (padded_value (y := y) input N Y) (tag_width input N (threshold normal c j K input N C))
  exact H.output (fun _ => rfl)

end
end OwfCommit.V19TagProof
